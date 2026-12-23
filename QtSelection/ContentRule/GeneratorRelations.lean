import QtSelection.ContentRule.SplitRelations
import QtSelection.ContentRule.WedgeSplittingCharts
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# The splitting on the generators of a lifted ideal

Let `F i` be the generators of the rows of the three ideals of a point of the union graph over
`ℂ[e₁, e₂] / (e₁ ^ 2, e₂ ^ 2)`, regarded as polynomials in `y` over the polynomials in `x`. We show
that the splitting of the `2 d` variables into two sets of `d` variables maps products of the
generators of the output to combinations of the products of the generators of the inputs, provided
that it maps the exterior power of the ideal of the output to the product of the exterior powers of
the ideals of the inputs (`eventually_hasSplitRelations`).

The standard monomials are independent modulo each ideal, and modulo the nilpotent ideal `(e₁, e₂)`
the generator of the row `i` is the first monomial after this row. So the generators span the ideal
over the polynomials in `x` (`rowPolynomial_mem_span`). For large `m` the generators of the first
`m` rows have degree less than `m` in `y`, and the other generators have no terms of degree less
than `m`. The coefficients of the splitting are the numbers `splitValue`, up to a common sign
(`exists_coeff_splitDet`), since the quotient of the alternant of `2 d` exponents by the
differences between the two sets of variables is a Schur polynomial times the two Vandermonde
products.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset MvPolynomial TauCeti Geometry Geometry.Replication Geometry.HamiltonianFlow
  Geometry.MonomialChart.Atlas QtSelection.Geometry.RowPolynomials

section Span

variable {S : Type*} [CommRing S] {μ : YoungDiagram}

/-- A submodule which spans everything modulo a nilpotent ideal is everything. -/
private theorem eq_top_of_isNilpotent {M : Type*} [AddCommGroup M] [Module S M]
    {Q : Submodule S M} {𝔫 : Ideal S} (h𝔫 : IsNilpotent 𝔫) (h : ⊤ ≤ Q ⊔ 𝔫 • ⊤) : Q = ⊤ := by
  have key (n : ℕ) : ⊤ ≤ Q ⊔ 𝔫 ^ n • (⊤ : Submodule S M) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      rw [pow_succ, Submodule.mul_smul]
      refine (Submodule.smul_mono le_rfl h).trans ?_
      rw [Submodule.smul_sup]
      exact sup_le_sup_right Submodule.smul_le_right _
  obtain ⟨n, hn⟩ := h𝔫
  have := key n
  rwa [hn, Submodule.zero_eq_bot, Submodule.bot_smul, sup_bot_eq, top_le_iff] at this

/-- The polynomials which are congruent to the first monomials after the rows modulo a nilpotent
ideal span an ideal that contains them over the polynomials in `x`, if the standard monomials are
independent modulo the ideal. -/
theorem rowPolynomial_mem_span {I : Ideal (MvPolynomial (Fin 2) S)}
    (hI : LinearIndependent S fun c : μ.cells ↦
      Ideal.Quotient.mk I (X 0 ^ c.1.2 * X 1 ^ c.1.1 : MvPolynomial (Fin 2) S))
    {𝔫 : Ideal S} (h𝔫 : IsNilpotent 𝔫) {F : ℕ → MvPolynomial (Fin 2) S} (hF : ∀ i, F i ∈ I)
    (h : ∀ i, X 0 ^ μ.rowLen i * X 1 ^ i - F i ∈ 𝔫 • (⊤ : Submodule S (MvPolynomial (Fin 2) S)))
    {p : MvPolynomial (Fin 2) S} (hp : p ∈ I) :
    rowPolynomial S p ∈
      Submodule.span (Polynomial S) (Set.range fun i ↦ rowPolynomial S (F i)) := by
  set St := Submodule.span S (Set.range fun c : μ.cells ↦
    (X 0 ^ c.1.2 * X 1 ^ c.1.1 : MvPolynomial (Fin 2) S))
  set M := Submodule.span S (Set.range fun q : ℕ × ℕ ↦ X 0 ^ q.1 * F q.2)
  have htop : St ⊔ M = ⊤ := by
    refine eq_top_of_isNilpotent h𝔫 fun q _ ↦ ?_
    induction q using MvPolynomial.induction_on' with
    | add q q' hq hq' => exact add_mem (hq trivial) (hq' trivial)
    | monomial u a =>
      have hu : monomial u a = a • (X 0 ^ u 0 * X 1 ^ u 1 : MvPolynomial (Fin 2) S) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, smul_eq_C_mul]
      rw [hu]
      refine Submodule.smul_mem _ _ ?_
      by_cases hc : u 0 < μ.rowLen (u 1)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span
          ⟨⟨(u 1, u 0), (μ.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hc)⟩, rfl⟩))
      · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hc)
        have h₁ : (X 0 ^ u 0 * X 1 ^ u 1 : MvPolynomial (Fin 2) S) =
            X 0 ^ b * F (u 1) + X 0 ^ b * (X 0 ^ μ.rowLen (u 1) * X 1 ^ u 1 - F (u 1)) := by
          rw [hb]
          ring
        rw [h₁]
        refine add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.subset_span ⟨(b, u 1), rfl⟩))) (Submodule.mem_sup_right ?_)
        have h₂ := Submodule.mem_map_of_mem (f := LinearMap.mulLeft S (X 0 ^ b)) (h (u 1))
        rw [Submodule.map_smul''] at h₂
        exact Submodule.smul_mono le_rfl le_top h₂
  have hM : M ≤ I.restrictScalars S :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun q ↦ I.mul_mem_left _ (hF q.2))
  have hpM : p ∈ M := by
    obtain ⟨s, hs, q, hq, rfl⟩ := Submodule.mem_sup.mp (htop.ge (Submodule.mem_top (x := p)))
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hs
    have h₀ := Ideal.Quotient.eq_zero_iff_mem.mpr ((I.add_mem_iff_left (hM hq)).mp hp)
    have ha := Fintype.linearIndependent_iff.mp hI a (by
      rw [← h₀, map_sum]
      exact Finset.sum_congr rfl fun c _ ↦ (map_smul (Ideal.Quotient.mkₐ S I) _ _).symm)
    simpa [ha] using hq
  refine Submodule.span_induction (p := fun p _ ↦ rowPolynomial S p ∈ Submodule.span _ _)
    ?_ ?_ ?_ ?_ hpM
  · rintro _ ⟨⟨b, i⟩, rfl⟩
    have h₁ : rowPolynomial S (X 0 ^ b * F i) =
        (Polynomial.X ^ b : Polynomial S) • rowPolynomial S (F i) := by
      rw [map_mul, map_pow, rowPolynomial, aeval_X, Polynomial.smul_eq_C_mul, Polynomial.C_pow]
      rfl
    rw [h₁]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [map_zero]
    exact zero_mem _
  · intro q q' _ _ hq hq'
    rw [map_add]
    exact add_mem hq hq'
  · intro a q _ hq
    rw [map_smul, ← algebraMap_smul (Polynomial S) a]
    exact Submodule.smul_mem _ _ hq

private theorem isNilpotent_span {e₁ e₂ : S} (h₁ : e₁ * e₁ = 0) (h₂ : e₂ * e₂ = 0) :
    IsNilpotent (Ideal.span {e₁, e₂}) := by
  refine (Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (Set.toFinite _))).mpr
    (Ideal.span_le.mpr ?_)
  rintro _ (rfl | rfl)
  · exact mem_nilradical.mpr ⟨2, (pow_two _).trans h₁⟩
  · exact mem_nilradical.mpr ⟨2, (pow_two _).trans h₂⟩

private theorem coeff_rowPolynomial_mul (c b a : ℕ) (h : b ≠ a) :
    (rowPolynomial S (X 0 ^ c * X 1 ^ b)).coeff a = 0 := by
  have : rowPolynomial S (X 0 ^ c * X 1 ^ b) =
      Polynomial.C (Polynomial.X ^ c) * Polynomial.X ^ b := by simp [rowPolynomial]
  rw [this, Polynomial.coeff_C_mul_X_pow, ite_eq_right h.symm]

private theorem coeff_rowPolynomial_C_mul (s : S) (q : MvPolynomial (Fin 2) S) (a : ℕ) :
    (rowPolynomial S (C s * q)).coeff a = Polynomial.C s * (rowPolynomial S q).coeff a := by
  rw [← smul_eq_C_mul, map_smul, Polynomial.coeff_smul, Polynomial.smul_eq_C_mul]

private theorem mem_rowIdeal_map {I : Ideal (MvPolynomial (Fin 2) S)}
    {p : Polynomial (Polynomial S)} :
    p ∈ rowIdeal (I.map (namedPlaneEquiv S).toRingHom) ↔ ∃ q ∈ I, rowPolynomial S q = p := by
  have h (q) : rowPolynomial S q = rowsEquiv S (namedPlaneEquiv S q) := by
    refine DFunLike.congr_fun (f := rowPolynomial S)
      (g := (rowsEquiv S).toAlgHom.comp (namedPlaneEquiv S).toAlgHom) (algHom_ext fun i ↦ ?_) q
    change _ = rowsEquiv S (namedPlaneEquiv S (X i))
    refine (aeval_X _ _).trans ?_
    fin_cases i
    · simp only [Fin.zero_eta, namedPlaneEquiv_X_zero, rowsEquiv, AlgEquiv.trans_apply,
        renameEquiv_apply, rename_X]
      exact planeEquiv_X_zero.symm
    · simp only [Fin.mk_one, namedPlaneEquiv_X_one, rowsEquiv, AlgEquiv.trans_apply,
        renameEquiv_apply, rename_X]
      exact planeEquiv_X_one.symm
  constructor
  · intro hp
    obtain ⟨q, hq, hq'⟩ := (Ideal.mem_map_of_equiv (namedPlaneEquiv S).toRingEquiv _).mp
      (mem_rowIdeal.mp hp)
    refine ⟨q, hq, (h q).trans ?_⟩
    exact (congrArg (rowsEquiv S) hq').trans (AlgEquiv.apply_symm_apply _ _)
  · rintro ⟨q, hq, rfl⟩
    rw [h]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem (namedPlaneEquiv S).toRingHom hq)

end Span

section Coefficients

variable {B : Type*} [CommRing B] {d m : ℕ}

/-- The splitting is a multilinear function of the polynomials. -/
private theorem coeff_splitDet (g : Fin (d + d) → Polynomial B) (u : Fin (d + d) →₀ ℕ) :
    (splitDet m g).coeff u = ∑ K : Fin (d + d) → Fin m, (∏ v, (g v).coeff (K v)) *
      (splitDet m fun v ↦ (Polynomial.X ^ (K v : ℕ) : Polynomial B)).coeff u := by
  have hw (I : RowSet m (d + d)) : wedgeVec m g I = ∑ K : Fin (d + d) → Fin m,
      (∏ v, (g v).coeff (K v)) *
        wedgeVec m (fun v ↦ (Polynomial.X ^ (K v : ℕ) : Polynomial B)) I := by
    have h (f : Fin (d + d) → Polynomial B) : wedgeVec m f I =
        Matrix.detRowAlternating.toMultilinearMap fun b a ↦ (f b).coeff (RowSet.row I a) :=
      (Matrix.det_transpose _).symm
    have h₁ : (fun b a ↦ (g b).coeff (RowSet.row I a)) = fun b ↦ ∑ k : Fin m, (g b).coeff k •
        fun a ↦ (Polynomial.X ^ (k : ℕ) : Polynomial B).coeff (RowSet.row I a) := by
      ext b a
      simp [Polynomial.coeff_X_pow, Fin.val_inj]
    rw [h, h₁, MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by rw [MultilinearMap.map_smul_univ, h, smul_eq_mul]
  simp only [splitDet, coeff_sum, coeff_C_mul, hw, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private theorem prod_Ioi_eq {M : Type*} [CommMonoid M] {n : ℕ} (i : Fin n) (f : Fin n → M) :
    ∏ j ∈ Ioi i, f j = ∏ j, if i < j then f j else 1 := by
  rw [← Finset.prod_filter]
  exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl

/-- The Vandermonde product of two sets of `d` variables. -/
private theorem vandermonde_split (d : ℕ) : vandermonde (d + d) ℚ =
    (-1) ^ (d * d) * crossProduct ℚ d *
      (rename (Fin.castAdd d) (vandermonde d ℚ) * rename (Fin.natAdd d) (vandermonde d ℚ)) := by
  have h₁ (x y : Fin d) : Fin.castAdd d x < Fin.natAdd d y := by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h₂ (x y : Fin d) : ¬ Fin.natAdd d x < Fin.castAdd d y := (h₁ y x).not_gt
  have h₃ (x y : Fin d) : Fin.castAdd d x < Fin.castAdd d y ↔ x < y := Iff.rfl
  have h₄ (x y : Fin d) : Fin.natAdd d x < Fin.natAdd d y ↔ x < y := by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
    omega
  have h₅ : ∏ i : Fin d, ∏ j : Fin d, (X (Fin.castAdd d i) - X (Fin.natAdd d j)) =
      (-1) ^ (d * d) * crossProduct ℚ d := by
    simp only [crossProduct, ← neg_sub (X (Fin.natAdd d _)), Finset.prod_neg, Finset.card_univ,
      Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, pow_mul]
  rw [← h₅]
  simp only [vandermonde, prod_Ioi_eq, map_prod, apply_ite (rename _), map_sub, rename_X, map_one]
  simp only [Fin.prod_univ_add, h₁, h₂, h₃, h₄, ite_true, ite_false, Finset.prod_const_one,
    Finset.prod_mul_distrib]
  ring

/-- The splitting of powers of `y` has the coefficients `splitValue`, up to a common sign. -/
private theorem exists_coeff_splitDet_pow (d m : ℕ) : ∃ s : ℤ, s * s = 1 ∧
    ∀ K e : Fin (d + d) → Fin m,
      (splitDet m fun v ↦ (Polynomial.X ^ (K v : ℕ) : Polynomial ℚ)).coeff
        (Finsupp.equivFunOnFinite.symm fun v ↦ (e v : ℕ)) =
          s * splitValue (splitExponents e K) := by
  refine ⟨(-1) ^ (d * d), by rw [← mul_pow]; simp, fun K e ↦ ?_⟩
  set P := exponentSchur (d := d + d) (fun p ↦ splitExponents e K ⟨.output, p⟩) *
    rename (Fin.castAdd d) (vandermonde d ℚ) * rename (Fin.natAdd d) (vandermonde d ℚ) with hP
  have hdet : (splitDet m fun v ↦ (Polynomial.X ^ (K v : ℕ) : Polynomial ℚ)) =
      (((-1) ^ (d * d) : ℤ) : MvPolynomial _ ℚ) * P := by
    have hcross : crossProduct ℚ d ≠ 0 := by
      have h := vandermonde_ne_zero (d + d) ℚ
      rw [vandermonde_split] at h
      exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
    refine mul_left_cancel₀ hcross ?_
    rw [← evalDet_eq_crossProduct_mul fun v ↦ (Polynomial.degree_X_pow _).trans_lt
      (by exact_mod_cast (K v).isLt)]
    have h₁ : evalDet (fun v ↦ (Polynomial.X ^ (K v : ℕ) : Polynomial ℚ)) =
        alternant (Fin (d + d)) ℚ fun v ↦ (K v : ℕ) := by
      simp [evalDet, alternant_def]
    have h₂ := vandermonde_mul_exponentSchur (d := d + d)
      (x := fun p ↦ splitExponents e K ⟨.output, p⟩) fun p ↦ Int.natCast_nonneg (K p)
    rw [h₁, hP]
    refine h₂.symm.trans ?_
    rw [vandermonde_split]
    push_cast
    ring
  have hpos : (∀ p, 0 ≤ splitExponents e K ⟨.left, p⟩) ∧ ∀ p, 0 ≤ splitExponents e K ⟨.right, p⟩ :=
    ⟨fun p ↦ Int.natCast_nonneg _, fun p ↦ Int.natCast_nonneg _⟩
  rw [hdet, splitValue, ite_eq_left hpos, ← map_intCast (C : ℚ →+* MvPolynomial _ ℚ), coeff_C_mul]
  congr 3
  ext v
  refine Fin.addCases (fun p ↦ ?_) (fun p ↦ ?_) v <;>
    simp [splitExponents, -Fin.natAdd_eq_addNat]

/-- The coefficients of the splitting are combinations of the numbers `splitValue`, up to a common
factor `s`, which is a sign. -/
theorem exists_coeff_splitDet (S : Type*) [CommRing S] [Algebra ℂ S] (d m : ℕ) :
    ∃ s : Polynomial S, ∀ (g : Fin (d + d) → Polynomial (Polynomial S)) (e : Fin (d + d) → Fin m),
      ∑ K : Fin (d + d) → Fin m, (∏ v, (g v).coeff (K v)) *
        Polynomial.C (algebraMap ℂ S (splitValue (splitExponents e K) : ℂ)) =
          s * (splitDet m g).coeff (Finsupp.equivFunOnFinite.symm fun v ↦ (e v : ℕ)) := by
  obtain ⟨s, hs, h⟩ := exists_coeff_splitDet_pow d m
  refine ⟨s, fun g e ↦ ?_⟩
  rw [coeff_splitDet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  let ψ : ℚ →+* Polynomial S := (Polynomial.C.comp (algebraMap ℂ S)).comp (Rat.castHom ℂ)
  have h₁ : (fun v ↦ (Polynomial.X ^ (K v : ℕ) : Polynomial (Polynomial S))) =
      fun v ↦ Polynomial.map ψ (Polynomial.X ^ (K v : ℕ)) := by simp
  have hs' : (s : Polynomial S) * s = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → Polynomial S) hs
  rw [h₁, ← map_splitDet, coeff_map, h, map_mul, map_intCast, mul_left_comm, ← mul_assoc _ _ (ψ _),
    hs', one_mul]
  rfl

end Coefficients

section Relations

variable {S : Type*} [CommRing S] [Algebra ℂ S] {d m : ℕ}

/-- If the splitting maps the generators of the output to the product of the ideals of the inputs,
then the matrices of the generators satisfy the relations of the splitting. -/
theorem hasSplitRelations_of_mem {F : Role → ℕ → MvPolynomial (Fin 2) S}
    {J₁ J₂ : Ideal (Polynomial (Polynomial S))}
    (hzero : ∀ r, ∀ i, m ≤ i → ∀ a < m, (rowPolynomial S (F r i)).coeff a = 0)
    (h₁ : ∀ p ∈ J₁, p ∈ Submodule.span (Polynomial S)
      (Set.range fun i ↦ rowPolynomial S (F .left i)))
    (h₂ : ∀ p ∈ J₂, p ∈ Submodule.span (Polynomial S)
      (Set.range fun i ↦ rowPolynomial S (F .right i)))
    (hWedge : ∀ K : Fin (d + d) → Fin m,
      splitDet m (fun v ↦ rowPolynomial S (F .output (K v))) ∈ wedgeIdeal d J₁ J₂) :
    HasSplitRelations d m fun r ↦ rowMatrix (F r) m := by
  classical
  obtain ⟨s, hs⟩ := exists_coeff_splitDet S d m
  intro K
  have hE := mem_span_basisProd (f := fun v i ↦ rowPolynomial S (F (variableRole d v) i))
    (fun v ↦ by
      refine Fin.addCases (fun p ↦ ?_) (fun p ↦ ?_) v
      · simpa only [sideIdeal, variableRole, Fin.append_left] using h₁
      · simpa only [sideIdeal, variableRole, Fin.append_right] using h₂) (hWedge K)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hE
  have hcoeff (b : Fin (d + d) → ℕ) (e : Fin (d + d) →₀ ℕ) :
      (basisProd (fun v i ↦ rowPolynomial S (F (variableRole d v) i)) b).coeff e =
        ∏ v, (rowPolynomial S (F (variableRole d v) (b v))).coeff (e v) := by
    simpa [basisProd] using
      coeff_prod_aeval (fun v ↦ rowPolynomial S (F (variableRole d v) (b v))) 1 e
  refine ⟨fun e' ↦ s * c fun v ↦ e' v, fun e ↦ ?_⟩
  refine (hs (fun v ↦ rowPolynomial S (F .output (K v))) e).trans ?_
  simp only [← hc, Finsupp.sum, coeff_sum, coeff_smul, smul_eq_mul, hcoeff, mul_assoc,
    ← Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_bij_ne_zero (fun e' _ _ v ↦ (e' v : ℕ))
    (fun e' _ h ↦ Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul h))
    (fun e' _ _ e'' _ _ h ↦ funext fun v ↦ Fin.ext (congrFun h v))
    (fun b _ hb ↦ ?_) fun _ _ _ ↦ rfl
  have hlt (v) : b v < m := by
    by_contra hv
    exact right_ne_zero_of_mul hb (Finset.prod_eq_zero (Finset.mem_univ v)
      (hzero _ _ (not_lt.mp hv) _ (e v).isLt))
  exact ⟨fun v ↦ ⟨b v, hlt v⟩, Finset.mem_univ _, hb, rfl⟩

/-- The generator of a row with the terms at two parameters `e₁` and `e₂`. -/
private def deformedRow (e₁ e₂ : S) (μ : YoungDiagram) (L j k : ℕ) (z w : ℤ → ℂ)
    (P : MvPolynomial (Fin 2) ℂ) (i : ℕ) : MvPolynomial (Fin 2) S :=
  X 0 ^ μ.rowLen i * X 1 ^ i -
    C (e₁ * algebraMap ℂ S (z i)) * (X 0 ^ (μ.rowLen i - j) * X 1 ^ (i + L)) -
    C (e₂ * algebraMap ℂ S (w (i - L - 1))) *
      (X 0 ^ (μ.rowLen i + k - 1) * X 1 ^ (i - L - 1)) +
    C (e₁ * e₂) * MvPolynomial.map (algebraMap ℂ S) P

variable {e₁ e₂ : S} {μ : YoungDiagram} {L j k : ℕ} {z w : ℤ → ℂ}

private theorem sub_deformedRow_mem (P : MvPolynomial (Fin 2) ℂ) (i : ℕ) :
    X 0 ^ μ.rowLen i * X 1 ^ i - deformedRow e₁ e₂ μ L j k z w P i ∈
      Ideal.span {e₁, e₂} • (⊤ : Submodule S (MvPolynomial (Fin 2) S)) := by
  have h₁ : e₁ ∈ Ideal.span {e₁, e₂} := Ideal.subset_span (Set.mem_insert _ _)
  have h₂ : e₂ ∈ Ideal.span {e₁, e₂} := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have key {a : S} (ha : a ∈ Ideal.span {e₁, e₂}) (q : MvPolynomial (Fin 2) S) :
      C a * q ∈ Ideal.span {e₁, e₂} • (⊤ : Submodule S (MvPolynomial (Fin 2) S)) := by
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem_smul ha trivial
  rw [deformedRow, sub_add, sub_sub, sub_sub_cancel, ← add_sub_assoc]
  exact sub_mem (add_mem (key (Ideal.mul_mem_right _ _ h₁) _) (key (Ideal.mul_mem_right _ _ h₂) _))
    (key (Ideal.mul_mem_right _ _ h₁) _)

private theorem coeff_rowPolynomial_map {P : MvPolynomial (Fin 2) ℂ} {a : ℕ}
    (h : ∀ c ∈ P.support, c 1 ≠ a) :
    (rowPolynomial S (MvPolynomial.map (algebraMap ℂ S) P)).coeff a = 0 := by
  rw [P.as_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [map_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    coeff_rowPolynomial_C_mul, coeff_rowPolynomial_mul _ _ _ (h c hc), mul_zero]

/-- The power `y ^ a` does not occur in the generator of the row `i` if exactly one of `i` and `a`
is large. -/
private theorem coeff_deformedRow {N m₀ i a : ℕ} {P : MvPolynomial (Fin 2) ℂ}
    (hz : ∀ i, (N : ℤ) ≤ i → z i = 0) (hw : ∀ i, (N : ℤ) ≤ i → w i = 0)
    (hP : m₀ ≤ i → P = 0) (hP' : ∀ c ∈ P.support, c 1 < m₀) (hm : N + L + 1 ≤ m) (hm₀ : m₀ ≤ m)
    (h : i < m ∧ m ≤ a ∨ m ≤ i ∧ a < m) :
    (rowPolynomial S (deformedRow e₁ e₂ μ L j k z w P i)).coeff a = 0 := by
  have h₁ : (rowPolynomial S (C (e₁ * algebraMap ℂ S (z i)) *
      (X 0 ^ (μ.rowLen i - j) * X 1 ^ (i + L)))).coeff a = 0 := by
    rw [coeff_rowPolynomial_C_mul]
    by_cases hi : N ≤ i
    · rw [hz _ (by omega), map_zero, mul_zero, map_zero, zero_mul]
    · rw [coeff_rowPolynomial_mul _ _ _ (by omega), mul_zero]
  have h₂ : (rowPolynomial S (C (e₂ * algebraMap ℂ S (w (i - L - 1))) *
      (X 0 ^ (μ.rowLen i + k - 1) * X 1 ^ (i - L - 1)))).coeff a = 0 := by
    rw [coeff_rowPolynomial_C_mul]
    by_cases hi : N + L + 1 ≤ i
    · rw [hw _ (by omega), map_zero, mul_zero, map_zero, zero_mul]
    · rw [coeff_rowPolynomial_mul _ _ _ (by omega), mul_zero]
  have h₃ : (rowPolynomial S (MvPolynomial.map (algebraMap ℂ S) P)).coeff a = 0 := by
    refine coeff_rowPolynomial_map fun c hc ↦ ?_
    have h₄ := hP' c hc
    by_cases hi : m₀ ≤ i
    · simp [hP hi] at hc
    · omega
  rw [deformedRow, map_add, map_sub, map_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_sub, h₁, h₂, coeff_rowPolynomial_mul _ _ _ (by omega),
    coeff_rowPolynomial_C_mul, h₃]
  simp

/-- The relations of the splitting for generators with terms at two parameters of square zero. -/
private theorem hasSplitRelations_deformedRow {N m₀ : ℕ} {μ : Role → YoungDiagram}
    {z w : Role → ℤ → ℂ} {I : Role → Ideal (MvPolynomial (Fin 2) S)}
    {H : Role → ℕ → MvPolynomial (Fin 2) ℂ} (h₁ : e₁ * e₁ = 0) (h₂ : e₂ * e₂ = 0)
    (hI : ∀ r, LinearIndependent S fun c : (μ r).cells ↦
      Ideal.Quotient.mk (I r) (X 0 ^ c.1.2 * X 1 ^ c.1.1))
    (hmem : ∀ r i, deformedRow e₁ e₂ (μ r) L j k (z r) (w r) (H r i) i ∈ I r)
    (hz : ∀ r i, (N : ℤ) ≤ i → z r i = 0) (hw : ∀ r i, (N : ℤ) ≤ i → w r i = 0)
    (hH : ∀ r i, m₀ ≤ i → H r i = 0) (hH' : ∀ r i, ∀ c ∈ (H r i).support, c 1 < m₀)
    (hm : N + L + 1 ≤ m) (hm₀ : m₀ ≤ m)
    (hWedge : ∀ g : Fin (d + d) → Polynomial (Polynomial S),
      (∀ i, g i ∈ rowIdeal ((I .output).map (namedPlaneEquiv S).toRingHom)) →
      (∀ i, (g i).degree < m) →
        splitDet m g ∈ wedgeIdeal d (rowIdeal ((I .left).map (namedPlaneEquiv S).toRingHom))
          (rowIdeal ((I .right).map (namedPlaneEquiv S).toRingHom))) :
    HasSplitRelations d m fun r ↦
      rowMatrix (fun i ↦ deformedRow e₁ e₂ (μ r) L j k (z r) (w r) (H r i) i) m := by
  have hspan (r : Role) : ∀ p ∈ rowIdeal ((I r).map (namedPlaneEquiv S).toRingHom),
      p ∈ Submodule.span (Polynomial S) (Set.range fun i ↦
        rowPolynomial S (deformedRow e₁ e₂ (μ r) L j k (z r) (w r) (H r i) i)) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_rowIdeal_map.mp hp
    exact rowPolynomial_mem_span (hI r) (isNilpotent_span h₁ h₂) (hmem r)
      (fun i ↦ sub_deformedRow_mem _ i) hq
  refine hasSplitRelations_of_mem (fun r i hi a ha ↦ coeff_deformedRow (hz r) (hw r) (hH r i)
    (hH' r i) hm hm₀ (.inr ⟨hi, ha⟩)) (hspan .left) (hspan .right) fun K ↦ ?_
  refine hWedge _ (fun v ↦ mem_rowIdeal_map.mpr ⟨_, hmem _ _, rfl⟩) fun v ↦ ?_
  exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun a ha ↦
    coeff_deformedRow (hz _) (hw _) (hH _ _) (hH' _ _) hm hm₀ (.inl ⟨(K v).isLt, ha⟩)

end Relations

variable {d N : ℕ} {T : DiagramTriple} {L j k : ℕ} {z w : Role × Fin N → ℂ}

/-- If the splitting maps the exterior powers of the ideal of the output to the products of the
exterior powers of the ideals of the inputs, then the generators of the rows satisfy the relations
of the splitting. -/
theorem eventually_hasSplitRelations {I : Role → Ideal (MvPolynomial (Fin 2) BiDual)}
    {H : Role → ℕ → MvPolynomial (Fin 2) ℂ} (hI : IsGraphPoint BiDual T I)
    (hLift : ∀ r, IsRowLift (T.diagram r) N L j k (extendRow z r) (extendRow w r) (I r) (H r))
    (hWedge : ∀ {m : ℕ}, T.output.card ≤ m →
      ∀ g : Fin (d + d) → Polynomial (Polynomial BiDual),
        (∀ i, g i ∈ rowIdeal (R := BiDual) ((I .output).map (namedPlaneEquiv BiDual).toRingHom)) →
        (∀ i, (g i).degree < m) →
          splitDet m g ∈ wedgeIdeal d
            (rowIdeal (R := BiDual) ((I .left).map (namedPlaneEquiv BiDual).toRingHom))
            (rowIdeal (R := BiDual) ((I .right).map (namedPlaneEquiv BiDual).toRingHom))) :
    ∀ᶠ m in Filter.atTop, HasSplitRelations (S := BiDual) d m fun r ↦
      rowMatrix (S := BiDual) (fun i ↦ rowGenerator (T.diagram r) L j k (extendRow z r)
        (extendRow w r) (H r i) i) m := by
  choose m₀ h₀ h₀' using fun r ↦ (hLift r).bounded
  have hle (r : Role) : m₀ r ≤ max (m₀ .left) (max (m₀ .right) (m₀ .output)) := by
    cases r <;> simp
  filter_upwards [Filter.eventually_ge_atTop T.output.card,
    Filter.eventually_ge_atTop (N + L + 1),
    Filter.eventually_ge_atTop (max (m₀ .left) (max (m₀ .right) (m₀ .output)))] with m h₁ h₂ h₃
  exact hasSplitRelations_deformedRow (S := BiDual) (e₁ := BiDual.first) (e₂ := BiDual.second)
    (by ext <;> simp [BiDual.first]) DualNumber.eps_mul_eps hI.independent
    (fun r ↦ (hLift r).mem) (fun r i hi ↦ (hLift r).left_eq_zero i (.inr hi))
    (fun r i hi ↦ (hLift r).right_eq_zero i (.inr hi)) (fun r i hi ↦ h₀ r i ((hle r).trans hi))
    (fun r i c hc ↦ (h₀' r i c hc).trans_le (hle r)) h₂ h₃ (hWedge h₁)

end QtSelection.ContentRule
