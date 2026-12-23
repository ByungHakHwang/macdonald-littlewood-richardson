import QtSelection.ContentRule.SchurResidueExpansion
import QtSelection.LR.Schur
import PartitionDivision.Mathlib.RingTheory.MvPolynomial.Antisymmetric
import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Coefficients of Schur polynomials as constant terms

A sequence of `d` exponents gives a Schur polynomial in `d` variables with the sign of the
permutation that sorts the sequence. We write the coefficient of a rectangle in the product of three
such polynomials, and every Littlewood–Richardson coefficient, as the constant term of a product of
three alternants divided by the Vandermonde product. Inverting all variables gives a symmetry of
these constant terms.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Equiv MvPolynomial TauCeti SchurResidue

variable {d : ℕ}

section Schur

theorem later_zero (p : Fin d) : later 0 p = d - 1 - p := by
  simp only [later, Pi.zero_apply, and_true]
  rw [← Fin.card_Ioi]
  congr 1
  ext q
  simp

private theorem vandermonde_eq_prod_pairs :
    vandermonde d ℚ = ∏ e ∈ pairs (0 : Fin d → ℤ), (X e.1 - X e.2) := by
  rw [vandermonde, prod_sigma']
  exact prod_nbij' (fun e ↦ (e.1, e.2)) (fun e ↦ ⟨e.1, e.2⟩) (by simp [pairs]) (by simp [pairs])
    (by simp) (by simp) (by simp)

private theorem vandermonde_eq_alternant :
    vandermonde d ℚ = alternant (Fin d) ℚ fun j ↦ d - 1 - j := by
  rw [vandermonde_eq_prod_pairs, alternant_def]
  have := det_pow_card_gt fun i : Fin d ↦ (X i : MvPolynomial (Fin d) ℚ)
  simp only [pairs, Pi.zero_apply, and_true]
  rw [← this]
  congr 1
  ext i j : 2
  rw [Matrix.of_apply, Matrix.of_apply, ← later_zero]
  simp [later]

private theorem exists_quotient (x : Fin d → ℕ) : ∃ q : MvPolynomial (Fin d) ℚ,
    q.IsSymmetric ∧ alternant (Fin d) ℚ x = vandermonde d ℚ * q :=
  exists_isSymmetric_mul_eq_of_isAntisymmetric fun e ↦ by
    rw [rename_alternant, Units.smul_def]

/-- The symmetric polynomial `det (X_i ^ x_j) / ∏ i < j, (X_i - X_j)` of a sequence `x` of
exponents. For decreasing exponents this is a Schur polynomial. A permutation of the exponents
gives its sign, and repeated or negative exponents give zero. -/
def exponentSchur (x : Fin d → ℤ) : MvPolynomial (Fin d) ℚ :=
  if ∀ p, 0 ≤ x p then (exists_quotient fun p ↦ (x p).toNat).choose else 0

theorem vandermonde_mul_exponentSchur {x : Fin d → ℤ} (hx : ∀ p, 0 ≤ x p) :
    vandermonde d ℚ * exponentSchur x = alternant (Fin d) ℚ fun p ↦ (x p).toNat := by
  rw [exponentSchur, ite_eq_left hx]
  exact (exists_quotient fun p ↦ (x p).toNat).choose_spec.2.symm

theorem isSymmetric_exponentSchur (x : Fin d → ℤ) : (exponentSchur x).IsSymmetric := by
  unfold exponentSchur
  split_ifs
  · exact (exists_quotient fun p ↦ (x p).toNat).choose_spec.1
  · exact IsSymmetric.zero

/-- The exponents `μ_j + d - 1 - j` give the Schur polynomial of `μ`. -/
theorem exponentSchur_betaNumber (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ d) :
    exponentSchur (fun j : Fin d ↦ (μ.betaNumber d j : ℤ)) = diagramSchurPoly d ℚ μ := by
  refine mul_left_cancel₀ (vandermonde_ne_zero d ℚ) ?_
  rw [vandermonde_mul_exponentSchur fun _ ↦ Int.natCast_nonneg _, mul_comm,
    vandermonde_eq_alternant, diagramSchurPoly_mul_alternant d μ hμ]
  simp

/-- Permuting the exponents gives the sign of the permutation. -/
theorem exponentSchur_comp_perm (x : Fin d → ℤ) (σ : Perm (Fin d)) :
    exponentSchur (x ∘ σ) = (Perm.sign σ : ℤ) • exponentSchur x := by
  by_cases hx : ∀ p, 0 ≤ x p
  · refine mul_left_cancel₀ (vandermonde_ne_zero d ℚ) ?_
    rw [mul_smul_comm, vandermonde_mul_exponentSchur hx,
      vandermonde_mul_exponentSchur (x := x ∘ σ) fun p ↦ hx (σ p)]
    exact alternant_comp_perm σ fun p ↦ (x p).toNat
  · have h : ¬ ∀ p, 0 ≤ (x ∘ σ) p := fun h ↦ hx fun p ↦ by simpa using h (σ⁻¹ p)
    rw [exponentSchur, exponentSchur, ite_eq_right hx, ite_eq_right h, smul_zero]

/-- Repeated exponents give zero. -/
theorem exponentSchur_eq_zero {x : Fin d → ℤ} (hx : ¬ Function.Injective x) :
    exponentSchur x = 0 := by
  by_cases h : ∀ p, 0 ≤ x p
  · refine mul_left_cancel₀ (vandermonde_ne_zero d ℚ) ?_
    rw [vandermonde_mul_exponentSchur h, mul_zero, alternant_eq_zero_of_not_injective]
    exact fun hi ↦ hx fun p q hpq ↦ hi (congrArg Int.toNat hpq)
  · rw [exponentSchur, ite_eq_right h]

/-- The coefficient of the Schur polynomial of `ν` in a symmetric polynomial in `d` variables. -/
def schurCoefficient (d : ℕ) (ν : YoungDiagram) : MvPolynomial (Fin d) ℚ →ₗ[ℚ] ℚ :=
  lcoeff ℚ (Finsupp.equivFunOnFinite.symm fun j : Fin d ↦ ν.betaNumber d j) ∘ₗ
    LinearMap.mulRight ℚ (vandermonde d ℚ)

theorem schurCoefficient_apply (ν : YoungDiagram) (f : MvPolynomial (Fin d) ℚ) :
    schurCoefficient d ν f = (f * vandermonde d ℚ).coeff
      (Finsupp.equivFunOnFinite.symm fun j : Fin d ↦ ν.betaNumber d j) := rfl

open scoped Classical in
/-- The functional `schurCoefficient` reads the coefficients in the basis of Schur polynomials. -/
theorem schurCoefficient_diagramSchurPoly {ν ρ : YoungDiagram} (hν : ν.colLen 0 ≤ d)
    (hρ : ρ.colLen 0 ≤ d) :
    schurCoefficient d ν (diagramSchurPoly d ℚ ρ) = if ρ = ν then 1 else 0 := by
  rw [schurCoefficient_apply, vandermonde_eq_alternant, diagramSchurPoly_mul_alternant d ρ hρ]
  split_ifs with h
  · subst h
    simpa [Function.comp_def] using
      coeff_alternant_of_injective (R := ℚ) (ρ.strictAnti_betaNumber d).injective 1
  · rw [coeff_alternant]
    refine sum_eq_zero fun τ hτ ↦ (h ?_).elim
    have hτ : (fun j : Fin d ↦ ν.betaNumber d j) ∘ τ = fun j : Fin d ↦ ρ.betaNumber d j :=
      (mem_filter.mp hτ).2
    have hr := ((ν.strictAnti_betaNumber d).range_inj_of_wellFoundedGT
      (ρ.strictAnti_betaNumber d)).mp (by rw [← hτ, τ.surjective.range_comp])
    exact (YoungDiagram.eq_of_betaNumber_eq hν hρ (fun i hi ↦ congrFun hr ⟨i, hi⟩)).symm

/-- The coefficient of a Schur polynomial in a product of two is a Littlewood–Richardson
coefficient. -/
theorem schurCoefficient_mul {lam μ ν : YoungDiagram} (hν : ν.colLen 0 ≤ d) :
    schurCoefficient d ν (diagramSchurPoly d ℚ lam * diagramSchurPoly d ℚ μ) =
      LR.coefficient lam μ ν := by
  classical
  rw [LR.diagramSchurPoly_mul_eq_sum, map_sum]
  simp only [map_nsmul]
  by_cases hdeg : ν.card = lam.card + μ.card
  · have ht : YoungDiagram.ofPartition (ν.toPartition hdeg) = ν :=
      YoungDiagram.ofPartition_toPartition hdeg
    rw [Finset.sum_eq_single ⟨ν.toPartition hdeg, ht.symm ▸ hν⟩]
    · rw [schurCoefficient_diagramSchurPoly hν (ht.symm ▸ hν), ite_eq_left ht, ht]; simp
    · intro ρ _ hne
      rw [schurCoefficient_diagramSchurPoly hν ρ.2, ite_eq_right, smul_zero]
      intro h
      refine hne (Subtype.ext ?_)
      exact YoungDiagram.equivPartition.symm.injective (Subtype.ext (h.trans ht.symm))
    · simp
  · rw [LR.coefficient_eq_zero_of_card_ne hdeg, Nat.cast_zero]
    refine sum_eq_zero fun ρ _ ↦ ?_
    rw [schurCoefficient_diagramSchurPoly hν ρ.2, ite_eq_right, smul_zero]
    exact fun h ↦ hdeg (h ▸ YoungDiagram.card_ofPartition ρ.1)

/-- The diagram with `d` rows of length `r`. -/
def rectangle (d r : ℕ) : YoungDiagram where
  cells := range d ×ˢ range r
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, and_imp]
    exact fun h1 h2 ↦ ⟨h.1.trans_lt h1, h.2.trans_lt h2⟩

theorem rowLen_rectangle {r i : ℕ} (hi : i < d) : (rectangle d r).rowLen i = r := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells]
  simp [rectangle, hi]

end Schur

namespace SchurResidue

section Evaluation

/-- The substitution `X_i ↦ t_i ^ e`. -/
private def evalMon (e : ℤ) : MvPolynomial (Fin d) ℚ →ₐ[ℚ] Series d :=
  aeval fun i ↦ mon (Pi.single i e)

private theorem evalMon_monomial (e : ℤ) (m : Fin d →₀ ℕ) (r : ℚ) :
    evalMon e (monomial m r) = r • mon fun i ↦ (m i : ℤ) * e := by
  have := prod_mon_single m 1 e
  simp only [Perm.one_apply, inv_one] at this
  rw [evalMon, aeval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, this,
    Algebra.smul_def]

private theorem coeff_evalMon_one (P : MvPolynomial (Fin d) ℚ) (m : Fin d →₀ ℕ) :
    (evalMon 1 P).coeff (toLex fun i ↦ (m i : ℤ)) = P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | monomial m' r =>
    rw [evalMon_monomial, HahnSeries.coeff_smul, coeff_mon, coeff_monomial]
    have : (toLex fun i ↦ (m i : ℤ)) = (toLex fun i ↦ (m' i : ℤ) * 1) ↔ m' = m := by
      simp [funext_iff, Finsupp.ext_iff, eq_comm]
    by_cases h : m' = m
    · rw [ite_eq_left (this.mpr h), ite_eq_left h, smul_eq_mul, mul_one]
    · rw [ite_eq_right (mt this.mp h), ite_eq_right h, smul_zero]
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem coeff_evalMon_neg (P : MvPolynomial (Fin d) ℚ) (w : Lex (Fin d → ℤ)) :
    (evalMon (-1) P).coeff w = (evalMon 1 P).coeff (-w) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [evalMon_monomial, evalMon_monomial, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
      coeff_mon, coeff_mon]
    congr 2
    rw [neg_eq_iff_eq_neg]
    have : (toLex fun i ↦ (m i : ℤ) * -1) = -toLex fun i ↦ (m i : ℤ) * 1 := by
      refine ofLex.injective (funext fun i ↦ ?_)
      change (m i : ℤ) * -1 = -((m i : ℤ) * 1)
      ring
    rw [this]
  | add p q hp hq => simp only [map_add, HahnSeries.coeff_add, hp, hq]

private theorem evalMon_alternant (e : ℤ) (x : Fin d → ℕ) :
    evalMon e (alternant (Fin d) ℚ x) = alt fun p ↦ (x p : ℤ) * e := by
  rw [alternant_eq_sum, map_sum, alt, ← Equiv.sum_comp (Equiv.inv _)]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [Units.smul_def, map_zsmul, Equiv.inv_apply, Perm.sign_inv, map_prod]
  simp only [map_pow, evalMon, aeval_X]
  rw [prod_mon_single x τ⁻¹ e]
  rfl

private theorem evalMon_vandermonde (e : ℤ) :
    evalMon e (vandermonde d ℚ) = alt fun p ↦ (later 0 p : ℤ) * e := by
  rw [vandermonde_eq_alternant, evalMon_alternant]
  simp only [later_zero]

private theorem evalMon_one_vandermonde : evalMon 1 (vandermonde d ℚ) = prodDiff (pairs 0).val := by
  rw [evalMon_vandermonde, ← alt_later_zero]
  simp

/-- The sign of the reversal of the variables. -/
def revSign (d : ℕ) : ℤ := (Perm.sign (Fin.revPerm : Perm (Fin d)) : ℤ)

private theorem revSign_mul_self (d : ℕ) : revSign d * revSign d = 1 := by
  rw [revSign, ← Units.val_mul, Int.units_mul_self, Units.val_one]

private theorem alt_rev (x : Fin d → ℤ) : alt (fun p ↦ x p.rev) = revSign d • alt x :=
  alt_comp x Fin.revPerm

private theorem alt_neg_later (c : ℤ) : alt (fun p : Fin d ↦ -(later 0 p : ℤ) + c) =
    revSign d • (mon (fun _ ↦ c - (d - 1)) * prodDiff (pairs 0).val) := by
  have h : (fun p : Fin d ↦ -(later 0 p : ℤ) + c) =
      (fun p ↦ (later 0 p.rev : ℤ)) + fun _ ↦ c - (d - 1) := by
    ext p
    have := p.isLt
    simp only [later_zero, Pi.add_apply, Fin.val_rev]
    omega
  rw [h, alt_add_const, alt_rev fun p ↦ (later 0 p : ℤ), alt_later_zero, mul_smul_comm]

private theorem prodDiff_pairs_ne_zero : prodDiff (pairs (0 : Fin d → ℤ)).val ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun e he ↦ varDiff_ne_zero (LT.lt.ne ?_)
  simpa [pairs] using he

/-- A coefficient of an antisymmetric polynomial as a constant term. -/
private theorem factorial_mul_coeff {P : MvPolynomial (Fin d) ℚ} (hP : P.IsAntisymmetric)
    (y : Fin d → ℕ) : (d.factorial : ℚ) * P.coeff (Finsupp.equivFunOnFinite.symm y) =
      (alt (fun p ↦ -(y p : ℤ)) * evalMon 1 P).coeff 0 := by
  have h (σ : Perm (Fin d)) : P.coeff (Finsupp.equivFunOnFinite.symm (y ∘ σ)) =
      (Perm.sign σ : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm y) := by
    have h1 : (Finsupp.equivFunOnFinite.symm (y ∘ σ)).mapDomain σ =
        Finsupp.equivFunOnFinite.symm y := by
      ext i
      obtain ⟨j, rfl⟩ := σ.surjective i
      rw [Finsupp.mapDomain_apply_of_injective σ.injective]
      rfl
    rw [← coeff_rename_mapDomain σ σ.injective, h1, hP σ, coeff_smul, zsmul_eq_mul]
  rw [alt, sum_mul, HahnSeries.coeff_sum]
  have h2 (σ : Perm (Fin d)) :
      ((Perm.sign σ : ℤ) • mon ((fun p ↦ -(y p : ℤ)) ∘ σ) * evalMon 1 P).coeff 0 =
        P.coeff (Finsupp.equivFunOnFinite.symm y) := by
    rw [smul_mul_assoc, HahnSeries.coeff_smul, coeff_mon_mul]
    have h3 : (0 - toLex ((fun p ↦ -(y p : ℤ)) ∘ σ) : Lex (Fin d → ℤ)) =
        toLex fun i ↦ ((Finsupp.equivFunOnFinite.symm (y ∘ σ) i : ℕ) : ℤ) := by
      refine ofLex.injective (funext fun i ↦ ?_)
      change 0 - -(y (σ i) : ℤ) = _
      simp
    rw [h3, coeff_evalMon_one, h, zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self]
    simp
  rw [sum_congr rfl fun σ _ ↦ h2 σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

end Evaluation

section Bridge

private theorem evalMon_exponentSchur_mul (e : ℤ) {x : Fin d → ℤ} (hx : ∀ p, 0 ≤ x p) :
    evalMon e (vandermonde d ℚ) * evalMon e (exponentSchur x) = alt fun p ↦ x p * e := by
  rw [← map_mul, vandermonde_mul_exponentSchur hx, evalMon_alternant]
  congr 1
  ext p
  rw [Int.toNat_of_nonneg (hx p)]

private theorem evalMon_exponentSchur {x : Fin d → ℤ} (hx : ∀ p, 0 ≤ x p) :
    evalMon 1 (exponentSchur x) = alt x * (prodDiff (pairs 0).val)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ prodDiff_pairs_ne_zero, mul_comm, ← evalMon_one_vandermonde,
    evalMon_exponentSchur_mul 1 hx]
  simp

private theorem prod_role_mul_const {K : Type*} [CommMonoid K] (f : Role → K) (c : K) :
    ∏ h, (f h * c) = (∏ h, f h) * c ^ 3 := by
  rw [prod_mul_distrib, prod_const]
  rfl

/-- The coefficient of a rectangle in the product of three Schur polynomials is a constant
term. -/
theorem factorial_mul_schurCoefficient {x : Role → Fin d → ℤ} (hx : ∀ h p, 0 ≤ x h p) (r : ℕ) :
    (d.factorial : ℚ) * schurCoefficient d (rectangle d r) (∏ h, exponentSchur (x h)) =
      revSign d * altResidue x (-r - (d - 1)) := by
  have hD := prodDiff_pairs_ne_zero (d := d)
  have hsymm : (∏ h, exponentSchur (x h)).IsSymmetric :=
    (symmetricSubalgebra (Fin d) ℚ).prod_mem fun h _ ↦ isSymmetric_exponentSchur (x h)
  rw [schurCoefficient_apply, mul_comm _ (vandermonde d ℚ), factorial_mul_coeff
    ((isAntisymmetric_vandermonde d ℚ).mul_isSymmetric hsymm)]
  have h1 : (fun p : Fin d ↦ -((rectangle d r).betaNumber d p : ℤ)) =
      fun p ↦ -(later 0 p : ℤ) + -r := by
    ext p
    rw [YoungDiagram.betaNumber_def, rowLen_rectangle p.isLt, later_zero]
    push_cast
    ring
  rw [h1, alt_neg_later, map_mul, map_prod, evalMon_one_vandermonde,
    prod_congr rfl fun h _ ↦ evalMon_exponentSchur (hx h), prod_role_mul_const,
    smul_mul_assoc, HahnSeries.coeff_smul, zsmul_eq_mul, altResidue]
  congr 2
  field_simp

/-- A Littlewood–Richardson coefficient is a constant term. -/
theorem factorial_mul_coefficient {lam μ ν : YoungDiagram} (hlam : lam.colLen 0 ≤ d)
    (hμ : μ.colLen 0 ≤ d) (hν : ν.colLen 0 ≤ d) {x : Role → Fin d → ℤ} {c : ℤ}
    (h1 : ∀ p : Fin d, x .left p = lam.betaNumber d p)
    (h2 : ∀ p : Fin d, x .right p = μ.betaNumber d p)
    (h3 : ∀ p : Fin d, x .output p.rev + c = -ν.betaNumber d p) :
    (d.factorial : ℚ) * LR.coefficient lam μ ν = revSign d * altResidue x c := by
  have hD := prodDiff_pairs_ne_zero (d := d)
  have hS {ρ : YoungDiagram} (hρ : ρ.colLen 0 ≤ d) := exponentSchur_betaNumber (d := d) ρ hρ
  have hsymm : (diagramSchurPoly d ℚ lam * diagramSchurPoly d ℚ μ).IsSymmetric := by
    rw [← hS hlam, ← hS hμ]
    exact (isSymmetric_exponentSchur _).mul (isSymmetric_exponentSchur _)
  rw [← schurCoefficient_mul hν, schurCoefficient_apply, mul_comm _ (vandermonde d ℚ),
    factorial_mul_coeff ((isAntisymmetric_vandermonde d ℚ).mul_isSymmetric hsymm)]
  have h4 : (fun p : Fin d ↦ -(ν.betaNumber d p : ℤ)) = (fun p ↦ x .output p.rev) + fun _ ↦ c :=
    funext fun p ↦ (h3 p).symm
  have h5 : ∏ h, alt (x h) = alt (x .left) * (alt (x .right) * alt (x .output)) := by
    change ∏ h ∈ {.left, .right, .output}, alt (x h) = _
    rw [prod_insert (by simp), prod_insert (by simp), prod_singleton]
  rw [h4, alt_add_const, alt_rev, map_mul, map_mul, evalMon_one_vandermonde, ← hS hlam, ← hS hμ,
    evalMon_exponentSchur fun _ ↦ Int.natCast_nonneg _,
    evalMon_exponentSchur fun _ ↦ Int.natCast_nonneg _, ← funext h1, ← funext h2,
    mul_smul_comm, smul_mul_assoc, HahnSeries.coeff_smul, zsmul_eq_mul, altResidue, h5]
  congr 2
  field_simp

/-- The constant term does not change if all variables are inverted. -/
theorem altResidue_neg_rev {x : Role → Fin d → ℤ} (hx : ∀ h p, 0 ≤ x h p) (c : ℤ) :
    altResidue x c = altResidue (fun h p ↦ -x h p.rev) (d - 1 - c) := by
  have hD := prodDiff_pairs_ne_zero (d := d)
  have hr : (revSign d : Series d) ^ 2 = 1 := by
    rw [← Int.cast_pow, sq, revSign_mul_self, Int.cast_one]
  have hr0 : (revSign d : Series d) ≠ 0 := fun h ↦ by simp [h] at hr
  let P := (∏ h, exponentSchur (x h)) * vandermonde d ℚ ^ 2
  have h1 : evalMon 1 P = (∏ h, alt (x h)) * (prodDiff (pairs 0).val)⁻¹ := by
    rw [map_mul, map_prod, map_pow, evalMon_one_vandermonde,
      prod_congr rfl fun h _ ↦ evalMon_exponentSchur (hx h), prod_role_mul_const]
    field_simp
  have hV : evalMon (-1) (vandermonde d ℚ) =
      (revSign d : Series d) * (mon (fun _ ↦ -((d : ℤ) - 1)) * prodDiff (pairs 0).val) := by
    rw [evalMon_vandermonde, ← zsmul_eq_mul]
    simpa using alt_neg_later (d := d) 0
  have hm : mon (fun _ : Fin d ↦ -((d : ℤ) - 1)) * mon (fun _ ↦ (d : ℤ) - 1) = 1 := by
    rw [← mon_add, ← mon_zero]; congr 1; ext; simp
  have hm0 : mon (fun _ : Fin d ↦ -((d : ℤ) - 1)) ≠ 0 := left_ne_zero_of_mul_eq_one hm
  have h2 : evalMon (-1) P =
      (∏ h, alt fun p ↦ -x h p.rev) * (mon (fun _ ↦ (d : ℤ) - 1) * (prodDiff (pairs 0).val)⁻¹) := by
    have h3 (h) : evalMon (-1) (exponentSchur (x h)) =
        (alt fun p ↦ -x h p.rev) *
          ((revSign d : Series d) * (evalMon (-1) (vandermonde d ℚ))⁻¹) := by
      have h4 := evalMon_exponentSchur_mul (-1) (hx h)
      have h5 : (alt fun p ↦ x h p * -1) = (revSign d : Series d) * alt fun p ↦ -x h p.rev := by
        rw [← zsmul_eq_mul, ← alt_rev]; simp
      rw [h5] at h4
      have hV0 : evalMon (-1) (vandermonde d ℚ) ≠ 0 := by
        rw [hV]; exact mul_ne_zero hr0 (mul_ne_zero hm0 hD)
      rw [← mul_assoc, eq_mul_inv_iff_mul_eq₀ hV0, mul_comm, h4, mul_comm]
    rw [map_mul, map_prod, map_pow, prod_congr rfl fun h _ ↦ h3 h, prod_role_mul_const, hV,
      eq_inv_of_mul_eq_one_right hm]
    field_simp
    rw [hr, mul_one]
  have h3 := coeff_evalMon_neg P (toLex fun _ ↦ c)
  have h4 : altResidue x c = (evalMon 1 P).coeff (-toLex fun _ ↦ c) := by
    rw [altResidue, mul_assoc, ← h1, coeff_mon_mul, zero_sub]
  have h5 : altResidue (fun h p ↦ -x h p.rev) (d - 1 - c) =
      (mon (fun _ ↦ -c) * evalMon (-1) P).coeff 0 := by
    have : (fun _ : Fin d ↦ (d : ℤ) - 1 - c) = (fun _ ↦ -c) + fun _ ↦ (d : ℤ) - 1 := by
      ext; simp; ring
    rw [altResidue, h2, this, mon_add]
    congr 1
    ring
  rw [h4, ← h3, h5, coeff_mon_mul]
  congr 1
  refine ofLex.injective (funext fun i ↦ ?_)
  change c = 0 - -c
  ring

theorem altResidue_add_const (x : Role → Fin d → ℤ) (k c : ℤ) :
    altResidue (fun h p ↦ x h p + k) c = altResidue x (c + 3 * k) := by
  have h1 (h) : (alt fun p ↦ x h p + k) = alt (x h) * mon fun _ ↦ k := by
    rw [mul_comm, ← alt_add_const]; rfl
  have h2 : (fun _ : Fin d ↦ c + 3 * k) =
      (fun _ ↦ c) + ((fun _ ↦ k) + ((fun _ ↦ k) + fun _ ↦ k)) := by
    ext; simp; ring
  rw [altResidue, altResidue, prod_congr rfl fun h _ ↦ h1 h, prod_role_mul_const, h2]
  simp only [mon_add]
  congr 1
  ring

end Bridge

end SchurResidue

end QtSelection.ContentRule
