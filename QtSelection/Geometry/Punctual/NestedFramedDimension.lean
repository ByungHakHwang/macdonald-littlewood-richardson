import QtSelection.Geometry.Punctual.FramedPairDimension
import QtSelection.Geometry.Punctual.NestedJordanKernel


/-!
# Parameter bound for a framed punctual pair with a residual line

In a Jordan frame, the residual line lies in the kernel of the first
matrix. Its normalized generator uses one fewer coefficient than the
number of Jordan blocks.
-/

namespace QtSelection.Geometry.Punctual

universe u

open Matrix

variable {K L : Type u} [Field K] [Infinite K] [Field L] [Algebra K L]

private theorem nestedParameterArithmetic (n c b : ℕ) (hn : 0 < n)
    (hc : c ≤ n * n) (hb : 0 < b) :
    c + (n + (b - 1)) - b + (n * n - c) ≤ n * n + n - 1 := by
  have hc' := Nat.sub_add_cancel hc
  generalize n * n = nn at *
  omega

/-- Adjoining a nonzero line in the kernel of the first matrix adds no
parameters to the uniform bound for a framed commuting nilpotent pair. -/
theorem exists_framedNilpotentPairWithLine_field_trdeg_le {n : Type u} [Fintype n] [DecidableEq n]
    [Nonempty n] (X Y : Matrix n n L) (v u : n → L)
    (hX : IsNilpotent X) (hY : IsNilpotent Y) (hXY : Commute X Y)
    (hXu : X *ᵥ u = 0) (hu : u ≠ 0) :
    ∃ (E : IntermediateField K L) (a : L), a ≠ 0 ∧
      (∀ i j, X i j ∈ E) ∧ (∀ i j, Y i j ∈ E) ∧
      (∀ i, v i ∈ E) ∧ (∀ i, (a • u) i ∈ E) ∧
      Algebra.trdeg K E ≤ (Fintype.card n * Fintype.card n + Fintype.card n - 1 : ℕ) := by
  classical
  obtain ⟨d, s, P₀, Q₀, hs, hSize, hP₀Q₀, hQ₀P₀, hXeq⟩ := exists_jordan_matrix_presentation X hX
  let j := JordanCell s
  have hj : Fintype.card j = Fintype.card n := by
    change Fintype.card (Σ i : Fin d, Fin (s i)) = _
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hSize
  let e : n ≃ j := Fintype.equivOfCardEq hj.symm
  have hP₀ : X * P₀ = P₀ * jordanShift s := by
    rw [hXeq, Matrix.mul_assoc (P₀ * jordanShift s) Q₀, hQ₀P₀, Matrix.mul_one]
  let W := jordanIntertwinerSubmodule s X
  let P₀' : W := ⟨P₀, (mem_jordanIntertwinerSubmodule_iff s).mpr hP₀⟩
  have hW : ∃ P : W, (P.val.submatrix id e).det ≠ 0 :=
    ⟨P₀', det_submatrix_ne_zero_of_rightInverse e hP₀Q₀⟩
  obtain ⟨piv, P', hPivCard, hDet, hBase⟩ :=
    exists_invertible_rectangular_matrix_with_base_coordinates (K := K) e W hW
  let P := P'.val
  have hP := (mem_jordanIntertwinerSubmodule_iff s).mp P'.property
  obtain ⟨Q, hPQ, hQP⟩ := exists_rectangular_inverse_of_det_ne_zero e P hDet
  let Z := jordanCentralizerOfIntertwines hPQ hQP hP hXY
  let w := Q *ᵥ v
  let z := Q *ᵥ u
  have hQX : Q * X = jordanShift s * Q := by
    calc
      _ = Q * (P * jordanShift s * Q) := congrArg (fun M ↦ Q * M) (eq_jordan_of_intertwines hPQ hP)
      _ = (Q * P) * jordanShift s * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQP, one_mul]
  have hz : jordanShift s *ᵥ z = 0 := by
    change jordanShift s *ᵥ (Q *ᵥ u) = 0
    rw [Matrix.mulVec_mulVec, ← hQX, ← Matrix.mulVec_mulVec, hXu, Matrix.mulVec_zero]
  have hz0 : z ≠ 0 := by
    intro h
    apply hu
    have e := eq_rectangularFrameVector u hPQ
    change u = P *ᵥ z at e
    rw [h, Matrix.mulVec_zero] at e
    exact e
  obtain ⟨i₀, hi₀⟩ := exists_jordanKernelTerminal_ne_zero hs hz hz0
  let a := (z (jordanTerminalCell hs i₀))⁻¹
  have ha : a ≠ 0 := inv_ne_zero hi₀
  let z₁ := a • z
  have hz₁ : jordanShift s *ᵥ z₁ = 0 := by
    change jordanShift s *ᵥ (a • z) = 0
    rw [Matrix.mulVec_smul, hz, smul_zero]
  have hpivot : z₁ (jordanTerminalCell hs i₀) = 1 := inv_mul_cancel₀ hi₀
  have hZ : IsNilpotent Z.val := hY.map (rectangularConjugate P Q hPQ hQP)
  let T := j ⊕ {i : Fin d // i ≠ i₀}
  let params : T → L := Sum.elim w (fun i ↦ z₁ (jordanTerminalCell hs i.val))
  let R := JordanFramedNilpotentRing K s T
  let C := {p : n × j // p ∉ piv}
  let φ₀ : R →ₐ[K] L := jordanFramedNilpotentAlgPoint Z hZ params
  let φ : MvPolynomial C R →ₐ[K] L := MvPolynomial.aevalTower φ₀ fun p ↦ P p.val.1 p.val.2
  let E := IntermediateField.adjoin K (Set.range φ)
  have hPmem (a : n) (b : j) : P a b ∈ E := by
    by_cases h : (a, b) ∈ piv
    · obtain ⟨k, hk⟩ := hBase (a, b) h
      change algebraMap K L k = P a b at hk
      exact hk ▸ E.algebraMap_mem k
    · exact IntermediateField.subset_adjoin K _ ⟨MvPolynomial.X ⟨(a, b), h⟩,
        MvPolynomial.aevalTower_X _ _ _⟩
  have hQmem (a : j) (b : n) : Q a b ∈ E :=
    Matrix.mem_subfield_of_mul_eq_one_of_mem_subfield_right e E.toSubfield hPQ hPmem a b
  have hJmem (a b : j) : jordanShift (K := L) s a b ∈ E := by
    unfold jordanShift
    split
    · exact E.one_mem
    · exact E.zero_mem
  have hZmem (a b : j) : Z.val a b ∈ E := by
    obtain ⟨z, hz⟩ := jordanCentralizerEntry_mem_range_framedPoint (K := K) hs Z hZ params a b
    exact IntermediateField.subset_adjoin K _ ⟨MvPolynomial.C z,
      (MvPolynomial.aevalTower_C _ _ _).trans hz⟩
  have hwmem (a : j) : w a ∈ E := by
    obtain ⟨z, hz⟩ := jordanFrameVector_mem_range_framedPoint (K := K) Z hZ params (Sum.inl a)
    exact IntermediateField.subset_adjoin K _ ⟨MvPolynomial.C z,
      (MvPolynomial.aevalTower_C _ _ _).trans hz⟩
  have hz₁mem (b : j) : z₁ b ∈ E := by
    rw [jordanKernelEntry_eq_if hs hz₁]
    split
    · exact E.zero_mem
    · by_cases h : b.1 = i₀
      · rw [h, hpivot]
        exact E.one_mem
      · obtain ⟨p, hp⟩ := jordanFrameVector_mem_range_framedPoint (K := K) Z hZ params
          (Sum.inr ⟨b.1, h⟩)
        exact IntermediateField.subset_adjoin K _ ⟨MvPolynomial.C p,
          (MvPolynomial.aevalTower_C _ _ _).trans hp⟩
  refine ⟨E, a, ha, ?_, ?_, ?_, ?_, ?_⟩
  · have hx : X = P * jordanShift s * Q := eq_jordan_of_intertwines hPQ hP
    intro a b
    rw [hx]
    exact matrix_mul_entries_mem E (matrix_mul_entries_mem E hPmem hJmem) hQmem a b
  · have hy : Y = P * Z.val * Q := eq_rectangularConjugate hPQ hQP
    intro a b
    rw [hy]
    exact matrix_mul_entries_mem E (matrix_mul_entries_mem E hPmem hZmem) hQmem a b
  · have hv : v = P *ᵥ w := eq_rectangularFrameVector v hPQ
    intro a
    rw [hv, Matrix.mulVec, dotProduct]
    exact E.toSubfield.sum_mem fun b _ ↦ E.mul_mem (hPmem a b) (hwmem b)
  · have hVec : a • u = P *ᵥ z₁ := by
      change a • u = P *ᵥ (a • z)
      rw [Matrix.mulVec_smul, ← eq_rectangularFrameVector u hPQ]
    intro b
    rw [hVec, Matrix.mulVec, dotProduct]
    exact E.toSubfield.sum_mem fun i _ ↦ E.mul_mem (hPmem b i) (hz₁mem i)
  · have hPiv : piv.card = Fintype.card (JordanCoordinate s) := hPivCard.trans
      (finrank_jordanIntertwiner_of_invertible P₀ Q₀ hP₀Q₀ hQ₀P₀ hP₀)
    have hC : Fintype.card C = Fintype.card n * Fintype.card n - Fintype.card (JordanCoordinate s) := by
      change Fintype.card {p : n × j // p ∉ piv} = _
      rw [Fintype.card_subtype_compl, Fintype.card_prod, hj, Fintype.card_coe, hPiv]
    have hpiv_le : Fintype.card (JordanCoordinate s) ≤ Fintype.card n * Fintype.card n := by
      simpa only [Fintype.card_prod, hj, hPiv] using Finset.card_le_univ piv
    have hd_pos : 0 < Fintype.card (Fin d) := Fintype.card_pos_iff.mpr
      ⟨(e (Classical.choice ‹Nonempty n›)).1⟩
    have hT : Fintype.card T = Fintype.card j + (Fintype.card (Fin d) - 1) := by
      change Fintype.card (j ⊕ {i : Fin d // i ≠ i₀}) = _
      have hOther := Fintype.card_subtype_compl (fun i : Fin d ↦ i = i₀)
      rw [Fintype.card_subtype_eq] at hOther
      rw [Fintype.card_sum, hOther]
    have hdim : ringKrullDim R ≤ (Fintype.card (JordanCoordinate s) + Fintype.card T -
        Fintype.card (Fin d) : ℕ) := ringKrullDim_jordanFramedNilpotent_le K s hs
    have hRemaining : Fintype.card (JordanCoordinate s) + Fintype.card T -
        Fintype.card (Fin d) + Fintype.card C ≤ Fintype.card n * Fintype.card n +
        Fintype.card n - 1 := by
      calc
        _ = Fintype.card (JordanCoordinate s) +
            (Fintype.card n + (Fintype.card (Fin d) - 1)) - Fintype.card (Fin d) +
            (Fintype.card n * Fintype.card n - Fintype.card (JordanCoordinate s)) := by
          rw [hT, hC, hj]
        _ ≤ _ := nestedParameterArithmetic _ _ _ Fintype.card_pos hpiv_le hd_pos
    let hR : Algebra.FiniteType K R := jordanFramedNilpotentRing_finiteType K s
    exact trdeg_adjoin_mvPolynomial_eval_le φ hdim hRemaining

/-- Over an infinite coefficient field, a framed pair of commuting
nilpotent `n`-by-`n` matrices is defined over a subfield of transcendence
degree at most `n²+n-1`. -/
theorem exists_framedNilpotentPair_field_trdeg_le {n : Type u} [Fintype n] [DecidableEq n]
    [Nonempty n] (X Y : Matrix n n L) (v : n → L) (hX : IsNilpotent X) (hY : IsNilpotent Y)
    (hXY : Commute X Y) :
    ∃ E : IntermediateField K L, (∀ i j, X i j ∈ E) ∧ (∀ i j, Y i j ∈ E) ∧
      (∀ i, v i ∈ E) ∧
      Algebra.trdeg K E ≤ (Fintype.card n * Fintype.card n + Fintype.card n - 1 : ℕ) := by
  classical
  obtain ⟨u, hu, hXu⟩ : ∃ u ≠ 0, X *ᵥ u = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mpr ?_
    obtain ⟨k, hk⟩ := hX
    exact IsNilpotent.eq_zero ⟨k, by rw [← Matrix.det_pow, hk, Matrix.det_zero]⟩
  obtain ⟨E, -, -, hXE, hYE, hvE, -, hE⟩ :=
    exists_framedNilpotentPairWithLine_field_trdeg_le (K := K) X Y v u hX hY hXY hXu hu
  exact ⟨E, hXE, hYE, hvE, hE⟩

end QtSelection.Geometry.Punctual
