import QtSelection.LR.Horn.Spectra.Weyl

/-!
# Inertia of Hermitian Schur complements

The number of eigenvalues with a given strict sign is the largest
dimension on which the corresponding signed quadratic form is positive.
Thus it is invariant under invertible congruence. Two block congruences
relate the inertia of a shifted Schur complement to that of the summands.
-/

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace ComplexConjugate

namespace QtSelection.LR.Horn

section Inertia

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}

/-- The number of eigenvalues positive after scaling by the real sign. -/
def inertiaCount (ε : ℝ) (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i ↦ 0 < ε * hA.eigenvalues i).card

private def hermitianForm (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : ℝ :=
  (⟪x, A.toEuclideanLin x⟫_ℂ).re

private theorem hermitianForm_eq_dotProduct (A : Matrix ι ι ℂ)
    (x : EuclideanSpace ℂ ι) :
    hermitianForm A x = (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re := by
  rw [hermitianForm, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    dotProduct_comm]

private theorem toEuclideanLin_eigenvector (hA : A.IsHermitian) (i : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis i) =
      (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i := by
  apply PiLp.ext
  intro j
  simp only [Matrix.toLpLin_apply, PiLp.smul_apply]
  exact congrFun (hA.mulVec_eigenvectorBasis i) j

private theorem eigenbasis_repr_apply (hA : A.IsHermitian) (x : EuclideanSpace ℂ ι) (i : ι) :
    hA.eigenvectorBasis.repr (A.toEuclideanLin x) i =
      (hA.eigenvalues i : ℂ) * hA.eigenvectorBasis.repr x i := by
  have hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    ← hSym (hA.eigenvectorBasis i) x, toEuclideanLin_eigenvector hA i,
    inner_smul_left, Complex.conj_ofReal]

private theorem hermitianForm_eq_sum_eigenvalues (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ ι) :
    hermitianForm A x = ∑ i, hA.eigenvalues i * ‖hA.eigenvectorBasis.repr x i‖ ^ 2 := by
  rw [hermitianForm, ← hA.eigenvectorBasis.repr.inner_map_map x (A.toEuclideanLin x),
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((hA.eigenvectorBasis.repr (A.toEuclideanLin x) i) *
    conj (hA.eigenvectorBasis.repr x i)).re = _
  rw [eigenbasis_repr_apply hA, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private def eigenSpan (hA : A.IsHermitian) (s : Finset ι) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  Submodule.span ℂ (hA.eigenvectorBasis '' (s : Set ι))

private theorem finrank_eigenSpan (hA : A.IsHermitian) (s : Finset ι) :
    Module.finrank ℂ (eigenSpan hA s) = s.card := by
  have hRange : hA.eigenvectorBasis '' (s : Set ι) = Set.range (fun i : s ↦ hA.eigenvectorBasis i) := by
    ext x
    exact ⟨fun ⟨i, hi, he⟩ ↦ ⟨⟨i, hi⟩, he⟩, fun ⟨i, he⟩ ↦ ⟨i, i.property, he⟩⟩
  change Module.finrank ℂ (Submodule.span ℂ (hA.eigenvectorBasis '' (s : Set ι))) = _
  rw [hRange]
  exact (finrank_span_eq_card
    (hA.eigenvectorBasis.toBasis.linearIndependent.comp _ Subtype.val_injective)).trans
      (Fintype.card_coe s)

private theorem repr_eq_zero_of_notMem_eigenSpan (hA : A.IsHermitian)
    {s : Finset ι} {x : EuclideanSpace ℂ ι} (hx : x ∈ eigenSpan hA s)
    {i : ι} (hi : i ∉ s) : hA.eigenvectorBasis.repr x i = 0 := by
  have hs : (↑(hA.eigenvectorBasis.toBasis.repr x).support : Set ι) ⊆ s :=
    hA.eigenvectorBasis.toBasis.mem_span_image.mp hx
  exact Finsupp.notMem_support_iff.mp fun hm ↦ hi (hs hm)

private theorem exists_positive_space (ε : ℝ) (hA : A.IsHermitian) :
    ∃ S : Submodule ℂ (EuclideanSpace ℂ ι),
      Module.finrank ℂ S = inertiaCount ε hA ∧
      ∀ x ∈ S, x ≠ 0 → 0 < ε * hermitianForm A x := by
  let s := Finset.univ.filter fun i ↦ 0 < ε * hA.eigenvalues i
  refine ⟨eigenSpan hA s, finrank_eigenSpan hA s, ?_⟩
  intro x hx hx₀
  have hNe : hA.eigenvectorBasis.repr x ≠ 0 := by
    exact fun h ↦ hx₀ (hA.eigenvectorBasis.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show
    (hA.eigenvectorBasis.repr x : ι → ℂ) ≠ 0 from fun h ↦ hNe (PiLp.ext fun j ↦ congrFun h j))
  have hMem : i ∈ s := by
    by_contra hNot
    exact hi (repr_eq_zero_of_notMem_eigenSpan hA hx hNot)
  have hWeight : 0 < ε * hA.eigenvalues i := (Finset.mem_filter.mp hMem).2
  have hAll (j : ι) : 0 ≤ ε * hA.eigenvalues j * ‖hA.eigenvectorBasis.repr x j‖ ^ 2 := by
    by_cases hj : j ∈ s
    · exact mul_nonneg (Finset.mem_filter.mp hj).2.le (sq_nonneg _)
    · simp [repr_eq_zero_of_notMem_eigenSpan hA hx hj]
  rw [hermitianForm_eq_sum_eigenvalues hA, Finset.mul_sum]
  simp_rw [← mul_assoc]
  have hTerm : 0 < ε * hA.eigenvalues i * ‖hA.eigenvectorBasis.repr x i‖ ^ 2 :=
    mul_pos hWeight (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))
  exact hTerm.trans_le (Finset.single_le_sum (fun j _ ↦ hAll j) (Finset.mem_univ i))

private theorem finrank_le_inertiaCount (ε : ℝ) (hA : A.IsHermitian)
    (S : Submodule ℂ (EuclideanSpace ℂ ι))
    (hS : ∀ x ∈ S, x ≠ 0 → 0 < ε * hermitianForm A x) :
    Module.finrank ℂ S ≤ inertiaCount ε hA := by
  let s := Finset.univ.filter fun i ↦ 0 < ε * hA.eigenvalues i
  let T := eigenSpan hA sᶜ
  have hNonpos (x : EuclideanSpace ℂ ι) (hx : x ∈ T) : ε * hermitianForm A x ≤ 0 := by
    rw [hermitianForm_eq_sum_eigenvalues hA, Finset.mul_sum]
    simp_rw [← mul_assoc]
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : i ∈ sᶜ
    · have h : ¬ 0 < ε * hA.eigenvalues i :=
        fun hp ↦ (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (sq_nonneg _)
    · simp [repr_eq_zero_of_notMem_eigenSpan hA hx hi]
  have hInf : S ⊓ T = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    by_contra hx₀
    exact (hS x hx.1 hx₀).not_ge (hNonpos x hx.2)
  have hRank := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [hInf, finrank_bot, add_zero] at hRank
  have hBound := Submodule.finrank_le (S ⊔ T)
  rw [finrank_euclideanSpace, hRank] at hBound
  have hT : Module.finrank ℂ T = Fintype.card ι - s.card := by
    rw [show T = eigenSpan hA sᶜ from rfl, finrank_eigenSpan, Finset.card_compl]
  rw [hT] at hBound
  have hs : s.card ≤ Fintype.card ι := Finset.card_le_univ _
  change Module.finrank ℂ S ≤ s.card
  omega

private theorem inertiaCount_le_of_form_equiv (ε : ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ κ)
    (hEq : ∀ x, hermitianForm A x = hermitianForm B (e x)) :
    inertiaCount ε hA ≤ inertiaCount ε hB := by
  obtain ⟨S, hRank, hS⟩ := exists_positive_space ε hA
  have hBound := finrank_le_inertiaCount ε hB (S.map e.toLinearMap) (by
    rintro y ⟨x, hx, rfl⟩ hy
    change 0 < ε * hermitianForm B (e x)
    rw [← hEq]
    exact hS x hx fun h ↦ hy (by simp [h]))
  rwa [e.finrank_map_eq, hRank] at hBound

private theorem inertiaCount_eq_of_form_equiv (ε : ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ κ)
    (hEq : ∀ x, hermitianForm A x = hermitianForm B (e x)) :
    inertiaCount ε hA = inertiaCount ε hB := by
  apply le_antisymm (inertiaCount_le_of_form_equiv ε hA hB e hEq)
  apply inertiaCount_le_of_form_equiv ε hB hA e.symm
  intro y
  rw [hEq, LinearEquiv.apply_symm_apply]

/-- Invertible matrix congruence preserves every strict inertia count. -/
theorem inertiaCount_conjTranspose_mul_mul (ε : ℝ) (hA : A.IsHermitian)
    (P : Matrix ι ι ℂ) (hP : IsUnit P.det) :
    inertiaCount ε (Matrix.isHermitian_conjTranspose_mul_mul P hA) = inertiaCount ε hA := by
  let e := P.toLinearEquiv (EuclideanSpace.basisFun ι ℂ).toBasis hP
  apply inertiaCount_eq_of_form_equiv ε _ hA e
  intro x
  rw [hermitianForm_eq_dotProduct, hermitianForm_eq_dotProduct]
  have he : (e x).ofLp = P *ᵥ x.ofLp := by
    rw [show e x = P.toEuclideanLin x from by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      rfl]
    rfl
  rw [he]
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]


/-- Equal matrices have the same inertia count. -/
theorem inertiaCount_congr_matrix (ε : ℝ) {A' : Matrix ι ι ℂ}
    (h : A = A') (hA : A.IsHermitian) (hA' : A'.IsHermitian) :
    inertiaCount ε hA = inertiaCount ε hA' := by
  subst A'
  rfl

/-- Inertia counts characteristic roots with multiplicity and the prescribed strict sign. -/
theorem inertiaCount_eq_card_roots (ε : ℝ) (hA : A.IsHermitian) :
    inertiaCount ε hA = (A.charpoly.roots.filter fun z ↦ 0 < ε * z.re).card := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map]
  rfl

/-- The inertia counts add on a block diagonal direct sum. -/
theorem inertiaCount_fromBlocks (ε : ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    inertiaCount ε (hA.fromBlocks (by simp : (0 : Matrix ι κ ℂ)ᴴ = 0) hB) =
      inertiaCount ε hA + inertiaCount ε hB := by
  simp only [inertiaCount_eq_card_roots, Matrix.charpoly_fromBlocks_zero₁₂]
  rw [Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero),
    Multiset.filter_add, Multiset.card_add]

end Inertia

section SchurComplement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : Matrix ι ι ℂ}

/-- The shifted Schur complement of the sum is Hermitian. -/
theorem isHermitian_shifted_schurComplement (hL : L.IsHermitian) (hM : M.IsHermitian) :
    (M - M * (L + M)⁻¹ * M).IsHermitian := by
  have h := Matrix.isHermitian_conjTranspose_mul_mul M (hL.add hM).inv
  rw [hM.eq] at h
  exact hM.sub h

/-- The exact positive and negative inertia identities for the shifted
Schur complement, with either choice of the real sign. -/
theorem inertiaCount_schurComplement_add (ε : ℝ)
    (hL : L.IsHermitian) (hM : M.IsHermitian) (hN : IsUnit (L + M).det) :
    inertiaCount ε (hL.add hM) + inertiaCount ε (isHermitian_shifted_schurComplement hL hM) =
      inertiaCount ε hL + inertiaCount ε hM := by
  let N := L + M
  let Q := M - M * N⁻¹ * M
  let U := N⁻¹ * M
  let D₁ := Matrix.fromBlocks L 0 0 M
  let D₂ := Matrix.fromBlocks N 0 0 Q
  let C := Matrix.fromBlocks N M M M
  let P₁ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 1 0 1 1
  let P₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 1 U 0 1
  have hHermN : N.IsHermitian := hL.add hM
  have hHermQ : Q.IsHermitian := isHermitian_shifted_schurComplement hL hM
  have hHermD₁ : D₁.IsHermitian := hL.fromBlocks (by simp) hM
  have hHermD₂ : D₂.IsHermitian := hHermN.fromBlocks (by simp) hHermQ
  have hHermC : C.IsHermitian := hHermN.fromBlocks hM.eq hM
  have hP₁ : IsUnit P₁.det := by simp [P₁]
  have hP₂ : IsUnit P₂.det := by simp [P₂]
  have hConj₁ : P₁ᴴ * D₁ * P₁ = C := by
    simp [P₁, D₁, C, N, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have hUstar : Uᴴ = M * N⁻¹ := by
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, hM.eq, hHermN.inv.eq]
  have hNU : N * U = M := by
    dsimp only [U]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hN, Matrix.one_mul]
  have hUN : Uᴴ * N = M := by
    rw [hUstar, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hN, Matrix.mul_one]
  have hUpper : M * U + Q = M := by
    dsimp only [Q, U]
    rw [← Matrix.mul_assoc]
    abel
  have hConj₂ : P₂ᴴ * D₂ * P₂ = C := by
    simp [P₂, D₂, C, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      hNU, hUN, hUpper]
  have hCount₁ := inertiaCount_conjTranspose_mul_mul ε hHermD₁ P₁ hP₁
  have hCount₂ := inertiaCount_conjTranspose_mul_mul ε hHermD₂ P₂ hP₂
  have he₁ : inertiaCount ε hHermC = inertiaCount ε hL + inertiaCount ε hM := by
    rw [inertiaCount_fromBlocks ε hL hM |>.symm]
    exact (inertiaCount_congr_matrix ε hConj₁ _ hHermC).symm.trans hCount₁
  have he₂ : inertiaCount ε hHermC = inertiaCount ε hHermN + inertiaCount ε hHermQ := by
    rw [inertiaCount_fromBlocks ε hHermN hHermQ |>.symm]
    exact (inertiaCount_congr_matrix ε hConj₂ _ hHermC).symm.trans hCount₂
  exact he₂.symm.trans he₁

end SchurComplement

section Columns

variable {n : ℕ} {A L M : Matrix (Fin n) (Fin n) ℂ}

/-- If the positive and negative inertia counts exhaust the dimension,
the matrix has nonzero determinant. -/
theorem isUnit_det_of_inertia_sum_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hSum : inertiaCount 1 hA + inertiaCount (-1) hA = n) :
    IsUnit A.det := by
  let P := (Finset.univ : Finset (Fin n)).filter fun i ↦ 0 < hA.eigenvalues i
  let Q := (Finset.univ : Finset (Fin n)).filter fun i ↦ hA.eigenvalues i < 0
  have hD : Disjoint P Q := Finset.disjoint_left.mpr (fun i hi hj ↦
    ((Finset.mem_filter.mp hi).2).not_gt (Finset.mem_filter.mp hj).2)
  have hCard : (P ∪ Q).card = Fintype.card (Fin n) := by
    rw [Finset.card_union_of_disjoint hD, Fintype.card_fin]
    simpa only [inertiaCount, one_mul, neg_one_mul, neg_pos] using hSum
  have hAll : P ∪ Q = Finset.univ := (P ∪ Q).card_eq_iff_eq_univ.mp hCard
  apply isUnit_iff_ne_zero.mpr
  rw [hA.det_eq_prod_eigenvalues, Finset.prod_ne_zero_iff]
  intro i _
  have hi : i ∈ P ∪ Q := hAll.symm ▸ Finset.mem_univ _
  change Complex.ofReal (hA.eigenvalues i) ≠ 0
  rw [Complex.ofReal_ne_zero]
  rcases Finset.mem_union.mp hi with hi | hi
  · exact (Finset.mem_filter.mp hi).2.ne'
  · exact (Finset.mem_filter.mp hi).2.ne

/-- A strictly positive inertia count is witnessed by a normalized column. -/
theorem exists_signed_unit_column_of_inertiaCount_pos (ε : ℝ) (hA : A.IsHermitian)
    (hPos : 0 < inertiaCount ε hA) :
    ∃ u : Matrix (Fin n) (Fin 1) ℂ, uᴴ * u = 1 ∧
      0 < ε * ((uᴴ * A * u) 0 0).re := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hPos
  have hSign : 0 < ε * hA.eigenvalues i := (Finset.mem_filter.mp hi).2
  let x := hA.eigenvectorBasis i
  let u : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun j _ ↦ x.ofLp j
  refine ⟨u, ?_, ?_⟩
  · ext k l
    fin_cases k
    fin_cases l
    change (star x.ofLp ⬝ᵥ x.ofLp) = 1
    have hNorm : ‖x‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hInner : ⟪x, x⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hNorm]
      simp
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hInner
  · have he : ((uᴴ * A * u) 0 0).re = hA.eigenvalues i := by
      rw [hA.eigenvalues_eq, Matrix.mul_assoc]
      rfl
    rw [he]
    exact hSign

end Columns

end QtSelection.LR.Horn
