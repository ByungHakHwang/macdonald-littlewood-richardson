import QtSelection.ContentRule.SplitValues
import QtSelection.ContentRule.SchurResidue
import QtSelection.LR.SchurCoproduct

/-!
# Formulas for the coefficients of a splitting of the variables

The coefficients `splitValue` of a Schur polynomial in two sets of `d` variables have three
properties. For the exponents of three diagrams they are Littlewood–Richardson coefficients. If `d`
of the `2 d` exponents of the output are the numbers less than `d`, then they are the coefficients
of a rectangle in products of three Schur polynomials in `d` variables. Finally, the power sum in
`2 d` variables is the sum of the two power sums, so the coefficients obtained by moving one
exponent by a fixed number satisfy a linear relation.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Equiv MvPolynomial TauCeti

variable {d : ℕ}

section Polynomials

/-- The Schur polynomial in two sets of `d` variables times the two Vandermonde products. -/
private def splitPoly (c : Fin (d + d) → ℤ) : MvPolynomial (Fin (d + d)) ℚ :=
  exponentSchur c * (rename (Fin.castAdd d) (vandermonde d ℚ) *
    rename (Fin.natAdd d) (vandermonde d ℚ))

/-- The coefficient of the monomial with the exponents `e`, which is zero for negative `e`. -/
private def exponentCoeff (e c : Fin (d + d) → ℤ) : ℚ :=
  if ∀ i, 0 ≤ e i then (splitPoly c).coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (e i).toNat)
  else 0

/-- The exponents of the output. -/
private def output (τ : SplitIndex d → ℤ) : Fin (d + d) → ℤ := fun p ↦ τ ⟨.output, p⟩

/-- The exponents of the two inputs. -/
private def inputs (τ : SplitIndex d → ℤ) : Fin (d + d) → ℤ :=
  Fin.append (fun p : Fin d ↦ τ ⟨.left, p⟩) fun p : Fin d ↦ τ ⟨.right, p⟩

private theorem splitValue_eq (τ : SplitIndex d → ℤ) :
    splitValue τ = exponentCoeff (inputs τ) (output τ) := by
  rw [splitValue, exponentCoeff, splitPoly, ← mul_assoc]
  refine if_congr ?_ (congrArg _ (congrArg _ ?_)) rfl
  · simp only [Fin.forall_fin_add, inputs, Fin.append_left, Fin.append_right]
    rfl
  · ext i
    refine Fin.addCases (fun p ↦ ?_) (fun p ↦ ?_) i
    · simp only [inputs, Fin.append_left]
    · simp only [inputs, Fin.append_right]

private theorem mapDomain_add_eq_iff (m m' : Fin d →₀ ℕ) (e : Fin (d + d) → ℕ) :
    m.mapDomain (Fin.castAdd d) + m'.mapDomain (Fin.natAdd d) = Finsupp.equivFunOnFinite.symm e ↔
      m = Finsupp.equivFunOnFinite.symm (e ∘ Fin.castAdd d) ∧
        m' = Finsupp.equivFunOnFinite.symm (e ∘ Fin.natAdd d) := by
  have h1 (p) : (m.mapDomain (Fin.castAdd d) + m'.mapDomain (Fin.natAdd d)) (Fin.castAdd d p) =
      m p := by
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective d d),
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; simp [Fin.ext_iff] at hj; omega),
      add_zero]
  have h2 (p) : (m.mapDomain (Fin.castAdd d) + m'.mapDomain (Fin.natAdd d)) (Fin.natAdd d p) =
      m' p := by
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective d d),
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; simp [Fin.ext_iff] at hj; omega),
      zero_add]
  simp only [Finsupp.ext_iff, Fin.forall_fin_add, h1, h2]
  rfl

private theorem coeff_rename_mul_rename (P Q : MvPolynomial (Fin d) ℚ) (e : Fin (d + d) → ℕ) :
    (rename (Fin.castAdd d) P * rename (Fin.natAdd d) Q).coeff (Finsupp.equivFunOnFinite.symm e) =
      P.coeff (Finsupp.equivFunOnFinite.symm (e ∘ Fin.castAdd d)) *
        Q.coeff (Finsupp.equivFunOnFinite.symm (e ∘ Fin.natAdd d)) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P P' h h' =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, h']
  | monomial m r =>
    induction Q using MvPolynomial.induction_on' with
    | add Q Q' h h' =>
      simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, h']
    | monomial m' r' =>
      simp only [rename_monomial, monomial_mul_monomial, coeff_monomial, mapDomain_add_eq_iff,
        ite_and]
      split_ifs <;> simp

end Polynomials

section Coproduct

private theorem schurPoly_fin (n : ℕ) {a : ℕ} (p : a.Partition) :
    schurPoly (Fin n) ℚ p = diagramSchurPoly n ℚ (YoungDiagram.ofPartition p) := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]

private theorem schurCoefficient_eq_zero {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ d) {a : ℕ}
    {p : a.Partition} (hp : YoungDiagram.ofPartition p ≠ lam) :
    schurCoefficient d lam (schurPoly (Fin d) ℚ p) = 0 := by
  rw [schurPoly_fin]
  by_cases h : (YoungDiagram.ofPartition p).colLen 0 ≤ d
  · rw [schurCoefficient_diagramSchurPoly hlam h, ite_eq_right hp]
  · rw [diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp h), map_zero]

private theorem schurCoefficient_self {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ d) :
    schurCoefficient d lam (schurPoly (Fin d) ℚ (lam.toPartition rfl)) = 1 := by
  rw [schurPoly_fin, YoungDiagram.ofPartition_toPartition,
    schurCoefficient_diagramSchurPoly hlam hlam, ite_eq_left rfl]

private theorem toPartition_eq {a : ℕ} {lam : YoungDiagram} (h : lam.card = a) {p : a.Partition}
    (hp : YoungDiagram.ofPartition p = lam) : lam.toPartition h = p := by
  subst hp
  exact YoungDiagram.toPartition_ofPartition

/-- For the exponents of three diagrams, the value is the Littlewood–Richardson coefficient. -/
theorem splitValue_betaNumber {lam μ ν : YoungDiagram} (hlam : lam.colLen 0 ≤ d)
    (hμ : μ.colLen 0 ≤ d) (hν : ν.colLen 0 ≤ d + d) {τ : SplitIndex d → ℤ}
    (h₁ : ∀ p : Fin d, τ ⟨.left, p⟩ = lam.betaNumber d p)
    (h₂ : ∀ p : Fin d, τ ⟨.right, p⟩ = μ.betaNumber d p)
    (h₃ : ∀ p : Fin (d + d), τ ⟨.output, p⟩ = ν.betaNumber (d + d) p) :
    splitValue τ = LR.coefficient lam μ ν := by
  have he : (∀ p, inputs τ (Fin.castAdd d p) = lam.betaNumber d p) ∧
      ∀ p, inputs τ (Fin.natAdd d p) = μ.betaNumber d p :=
    ⟨fun p ↦ (Fin.append_left ..).trans (h₁ p), fun p ↦ (Fin.append_right ..).trans (h₂ p)⟩
  have hpos : ∀ i, 0 ≤ inputs τ i := Fin.forall_fin_add _ |>.mpr
    ⟨fun p ↦ he.1 p ▸ Int.natCast_nonneg _, fun p ↦ he.2 p ▸ Int.natCast_nonneg _⟩
  -- the coefficient of a product of Schur polynomials in the two sets of variables
  have hc {a b : ℕ} (p : a.Partition) (q : b.Partition) :
      (rename (Fin.castAdd d) (schurPoly (Fin d) ℚ p) *
        rename (Fin.natAdd d) (schurPoly (Fin d) ℚ q) * (rename (Fin.castAdd d) (vandermonde d ℚ) *
          rename (Fin.natAdd d) (vandermonde d ℚ))).coeff
            (Finsupp.equivFunOnFinite.symm fun i ↦ (inputs τ i).toNat) =
      schurCoefficient d lam (schurPoly (Fin d) ℚ p) *
        schurCoefficient d μ (schurPoly (Fin d) ℚ q) := by
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, coeff_rename_mul_rename]
    simp only [Function.comp_def, he, Int.toNat_natCast]
    rfl
  have h0 {a b : ℕ} (p : a.Partition) (q : b.Partition)
      (hpq : YoungDiagram.ofPartition p = lam → YoungDiagram.ofPartition q ≠ μ) :
      LR.coefficient (.ofPartition p) (.ofPartition q) ν •
        (schurCoefficient d lam (schurPoly (Fin d) ℚ p) *
          schurCoefficient d μ (schurPoly (Fin d) ℚ q)) = 0 := by
    by_cases hp : YoungDiagram.ofPartition p = lam
    · rw [schurCoefficient_eq_zero hμ (hpq hp), mul_zero, smul_zero]
    · rw [schurCoefficient_eq_zero hlam hp, zero_mul, smul_zero]
  have h0' {ab : ℕ × ℕ} (hab : ab ≠ (lam.card, μ.card)) (p : ab.1.Partition)
      (q : ab.2.Partition) := h0 p q fun hp hq ↦ hab <| by
    rw [← hp, ← hq, YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
  have h := LR.schurPoly_coproduct ℚ d d ν.card (ν.toPartition rfl)
  rw [schurPoly_fin, YoungDiagram.ofPartition_toPartition] at h
  rw [splitValue_eq, exponentCoeff, ite_eq_left hpos, splitPoly,
    show output τ = _ from funext h₃, exponentSchur_betaNumber ν hν, h]
  simp only [sum_mul, smul_mul_assoc, coeff_sum, coeff_smul, hc]
  by_cases hcard : ν.card = lam.card + μ.card
  · rw [sum_eq_single_of_mem (lam.card, μ.card) (mem_antidiagonal.mpr hcard.symm)
        fun ab _ hab ↦ sum_eq_zero fun p _ ↦ sum_eq_zero fun q _ ↦ h0' hab p q,
      sum_eq_single_of_mem (lam.toPartition rfl) (mem_univ _)
        fun p _ hp ↦ sum_eq_zero fun q _ ↦ h0 p q fun h ↦ (hp (toPartition_eq rfl h).symm).elim,
      sum_eq_single_of_mem (μ.toPartition rfl) (mem_univ _)
        fun q _ hq ↦ h0 _ q fun _ h ↦ hq (toPartition_eq rfl h).symm,
      schurCoefficient_self hlam, schurCoefficient_self hμ]
    simp
  · rw [LR.coefficient_eq_zero_of_card_ne hcard, Nat.cast_zero]
    refine sum_eq_zero fun ab hab ↦ sum_eq_zero fun p _ ↦ sum_eq_zero fun q _ ↦ h0' ?_ p q
    rintro rfl
    exact hcard (mem_antidiagonal.mp hab).symm

end Coproduct

section Permutations

/-- The permutation of `2 d` indices given by permutations of the two halves. -/
private def blockPerm (σ τ : Perm (Fin d)) : Perm (Fin (d + d)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ τ)

private theorem blockPerm_castAdd (σ τ : Perm (Fin d)) (i : Fin d) :
    blockPerm σ τ (Fin.castAdd d i) = Fin.castAdd d (σ i) := by
  simp [blockPerm, Equiv.permCongr_apply]

private theorem blockPerm_natAdd (σ τ : Perm (Fin d)) (i : Fin d) :
    blockPerm σ τ (Fin.natAdd d i) = Fin.natAdd d (τ i) := by
  rw [blockPerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inr, finSumFinEquiv_apply_right]

private theorem sign_blockPerm (σ τ : Perm (Fin d)) :
    Perm.sign (blockPerm σ τ) = Perm.sign σ * Perm.sign τ := by
  rw [blockPerm, Perm.sign_permCongr, Perm.sign_sumCongr]

private theorem append_comp_blockPerm (a b : Fin d → ℤ) (σ τ : Perm (Fin d)) :
    Fin.append (a ∘ σ) (b ∘ τ) = Fin.append a b ∘ blockPerm σ τ := by
  ext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simp [blockPerm_castAdd]
  · rw [Function.comp_apply, blockPerm_natAdd, Fin.append_right, Fin.append_right]; rfl

private theorem rename_splitPoly (c : Fin (d + d) → ℤ) (σ τ : Perm (Fin d)) :
    rename (blockPerm σ τ) (splitPoly c) = (Perm.sign (blockPerm σ τ) : ℤ) • splitPoly c := by
  rw [splitPoly, map_mul, map_mul, isSymmetric_exponentSchur, rename_rename, rename_rename,
    show ⇑(blockPerm σ τ) ∘ Fin.castAdd d = Fin.castAdd d ∘ σ from funext (blockPerm_castAdd σ τ),
    show ⇑(blockPerm σ τ) ∘ Fin.natAdd d = Fin.natAdd d ∘ τ from funext (blockPerm_natAdd σ τ),
    ← rename_rename, ← rename_rename, isAntisymmetric_vandermonde d ℚ σ,
    isAntisymmetric_vandermonde d ℚ τ, map_zsmul, map_zsmul, smul_mul_smul_comm, mul_smul_comm,
    sign_blockPerm, Units.val_mul]

private theorem exponentCoeff_comp (e c : Fin (d + d) → ℤ) (σ τ : Perm (Fin d)) :
    exponentCoeff (e ∘ blockPerm σ τ) c = (Perm.sign (blockPerm σ τ) : ℤ) * exponentCoeff e c := by
  have h1 : (Finsupp.equivFunOnFinite.symm fun i ↦ ((e ∘ blockPerm σ τ) i).toNat).mapDomain
      (blockPerm σ τ) = Finsupp.equivFunOnFinite.symm fun i ↦ (e i).toNat := by
    ext i
    obtain ⟨j, rfl⟩ := (blockPerm σ τ).surjective i
    rw [Finsupp.mapDomain_apply_of_injective (blockPerm σ τ).injective]
    rfl
  have h2 : (∀ i, 0 ≤ (e ∘ blockPerm σ τ) i) ↔ ∀ i, 0 ≤ e i :=
    (blockPerm σ τ).forall_congr_right (q := fun i ↦ 0 ≤ e i)
  rw [exponentCoeff, exponentCoeff, if_congr h2 rfl rfl]
  split_ifs
  · rw [← coeff_rename_mapDomain _ (blockPerm σ τ).injective, h1, rename_splitPoly, coeff_smul,
      zsmul_eq_mul]
  · rw [mul_zero]

private theorem exponentCoeff_comp_right (e c : Fin (d + d) → ℤ) (σ : Perm (Fin (d + d))) :
    exponentCoeff e (c ∘ σ) = (Perm.sign σ : ℤ) * exponentCoeff e c := by
  rw [exponentCoeff, exponentCoeff, splitPoly, exponentSchur_comp_perm, smul_mul_assoc, coeff_smul,
    zsmul_eq_mul, mul_ite, mul_zero]
  rfl

/-- Two antisymmetric functions of three sequences agree if they agree for decreasing sequences. -/
private theorem eq_of_strictAnti {f g : (Role → Fin d → ℤ) → ℚ}
    (hf : ∀ x (σ : Role → Perm (Fin d)),
      f (fun h ↦ x h ∘ σ h) = (∏ h, Perm.sign (σ h) : ℤˣ) * f x)
    (hg : ∀ x (σ : Role → Perm (Fin d)),
      g (fun h ↦ x h ∘ σ h) = (∏ h, Perm.sign (σ h) : ℤˣ) * g x) {x : Role → Fin d → ℤ}
    (h : ∀ σ : Role → Perm (Fin d), (∀ h, StrictAnti (x h ∘ σ h)) →
      f (fun h ↦ x h ∘ σ h) = g fun h ↦ x h ∘ σ h) : f x = g x := by
  by_cases hx : ∀ h, Function.Injective (x h)
  · let σ (h : Role) : Perm (Fin d) := Fin.revPerm.trans (Tuple.sort (x h))
    have hσ := h σ fun h ↦ ((Tuple.monotone_sort (x h)).strictMono_of_injective
      ((hx h).comp (Tuple.sort (x h)).injective)).comp_strictAnti Fin.rev_strictAnti
    rw [hf, hg] at hσ
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr (Units.ne_zero _)) hσ
  · simp only [Function.Injective, not_forall] at hx
    obtain ⟨h, p, q, hpq, hne⟩ := hx
    have h0 {f : (Role → Fin d → ℤ) → ℚ} (hf : ∀ x (σ : Role → Perm (Fin d)),
        f (fun h ↦ x h ∘ σ h) = (∏ h, Perm.sign (σ h) : ℤˣ) * f x) : f x = 0 := by
      have h1 := hf x (Pi.mulSingle h (swap p q))
      have h2 : (fun h' ↦ x h' ∘ (Pi.mulSingle h (swap p q) : Role → Perm (Fin d)) h') = x := by
        ext h' i
        by_cases hh : h' = h
        · subst hh
          rw [Pi.mulSingle_eq_same, Function.comp_apply, swap_apply_def]
          split_ifs with h3 h3
          · rw [h3, hpq]
          · rw [h3, hpq]
          · rfl
        · rw [Pi.mulSingle_eq_of_ne hh]; rfl
      rw [h2, prod_eq_single h (fun h' _ hh ↦ by rw [Pi.mulSingle_eq_of_ne hh, map_one])
        (by simp), Pi.mulSingle_eq_same, Perm.sign_swap hne] at h1
      push_cast at h1
      linarith
    rw [h0 hf, h0 hg]

end Permutations

@[to_additive]
private theorem prod_role {M : Type*} [CommMonoid M] (f : Role → M) :
    ∏ h, f h = f .left * f .right * f .output := by
  change ∏ h ∈ {.left, .right, .output}, f h = _
  rw [prod_insert (by simp), prod_insert (by simp), prod_singleton, mul_assoc]

section Joined

private theorem splitValue_joinedExponents_comp (n : ℤ) (x : Role → Fin d → ℤ)
    (σ : Role → Perm (Fin d)) : splitValue (joinedExponents n fun h ↦ x h ∘ σ h) =
      (∏ h, Perm.sign (σ h) : ℤˣ) * splitValue (joinedExponents n x) := by
  have h (x : Role → Fin d → ℤ) : splitValue (joinedExponents n x) =
      exponentCoeff (Fin.append (x .left) (x .right))
        (Fin.append (fun q : Fin d ↦ n - 1 - x .output q.rev) fun q : Fin d ↦ (q.rev : ℤ)) :=
    splitValue_eq _
  have h1 : Fin.append (fun q : Fin d ↦ n - 1 - (x .output ∘ σ .output) q.rev)
      (fun q : Fin d ↦ (q.rev : ℤ)) =
      Fin.append (fun q : Fin d ↦ n - 1 - x .output q.rev) (fun q : Fin d ↦ (q.rev : ℤ)) ∘
        blockPerm (Fin.revPerm.symm.permCongr (σ .output)) 1 := by
    rw [← append_comp_blockPerm]
    congr 1
    ext q
    simp
  rw [h, h, h1, append_comp_blockPerm, exponentCoeff_comp, exponentCoeff_comp_right, sign_blockPerm,
    sign_blockPerm, prod_role, Perm.sign_permCongr, Perm.sign_one]
  push_cast
  ring

private theorem rectangleCoefficient_comp (n : ℤ) (x : Role → Fin d → ℤ)
    (σ : Role → Perm (Fin d)) : rectangleCoefficient n (fun h ↦ x h ∘ σ h) =
      (∏ h, Perm.sign (σ h) : ℤˣ) * rectangleCoefficient n x := by
  simp only [rectangleCoefficient, exponentSchur_comp_perm, zsmul_eq_mul, prod_mul_distrib]
  rw [← Int.cast_prod, ← Units.coe_prod, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

private theorem exists_eq_betaNumber {a : Fin d → ℤ} (ha : StrictAnti a) (h0 : ∀ p, 0 ≤ a p) :
    ∃ lam : YoungDiagram, lam.colLen 0 ≤ d ∧ ∀ p : Fin d, a p = lam.betaNumber d p := by
  obtain ⟨lam, h1, h2⟩ := YoungDiagram.exists_eq_betaNumber_of_strictAnti
    (η := fun p ↦ (a p).toNat) fun p q hpq ↦ by have := ha hpq; have := h0 q; dsimp only; omega
  exact ⟨lam, h1, fun p ↦ by rw [h2, Int.toNat_of_nonneg (h0 p)]⟩

private theorem colLen_complement (m : ℕ) (ν : YoungDiagram) :
    (LR.Horn.rectangularComplement d m ν).colLen 0 ≤ d := by
  by_contra! h
  obtain ⟨h, -⟩ := (LR.Horn.mem_rectangularComplement ν).mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
  exact lt_irrefl d h

/-- The exponents of the complement of a diagram in a rectangle, in `2 d` rows. -/
private theorem betaNumber_complement {n : ℤ} (hn : 2 * d ≤ n) {ν : YoungDiagram}
    (hν : ν.rowLen 0 ≤ (n - 2 * d).toNat) (p : Fin (d + d)) :
    Fin.append (fun q : Fin d ↦ n - 1 - ν.betaNumber d q.rev) (fun q : Fin d ↦ (q.rev : ℤ)) p =
      (LR.Horn.rectangularComplement d (n - 2 * d).toNat ν).betaNumber (d + d) p := by
  refine Fin.addCases (fun q ↦ ?_) (fun q ↦ ?_) p
  · have h1 := (ν.rowLen_anti 0 q.rev (Nat.zero_le _)).trans hν
    have h2 := q.isLt
    rw [Fin.append_left, YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def, Fin.val_castAdd,
      LR.Horn.rowLen_rectangularComplement]
    rw [Fin.val_rev] at h1 ⊢
    omega
  · have h2 := q.isLt
    rw [Fin.append_right, YoungDiagram.betaNumber_def,
      LR.Horn.rowLen_rectangularComplement_eq_zero _ (by simp), Fin.val_natAdd, Fin.val_rev]
    omega

/-- For the exponents joined with the numbers less than `d`, the value is the coefficient of a
rectangle in the product of three Schur polynomials in `d` variables. -/
theorem splitValue_joinedExponents {n : ℤ} (hn : 2 * d ≤ n) {x : Role → Fin d → ℤ}
    (hx : ∀ p, 0 ≤ x .output p ∧ x .output p ≤ n - 1 - d) :
    splitValue (joinedExponents n x) = rectangleCoefficient n x := by
  refine eq_of_strictAnti (f := fun x ↦ splitValue (joinedExponents n x))
    (splitValue_joinedExponents_comp n) (rectangleCoefficient_comp n) fun σ hσ ↦ ?_
  replace hx (p) := hx (σ .output p)
  generalize hy : (fun h ↦ x h ∘ σ h) = y
  replace hσ (h) : StrictAnti (y h) := hy ▸ hσ h
  replace hx (p) : 0 ≤ y .output p ∧ y .output p ≤ n - 1 - d := hy ▸ hx p
  clear hy
  by_cases h0 : (∀ p, 0 ≤ y .left p) ∧ ∀ p, 0 ≤ y .right p
  · obtain ⟨lam, hlam, h1⟩ := exists_eq_betaNumber (hσ .left) h0.1
    obtain ⟨μ, hμ, h2⟩ := exists_eq_betaNumber (hσ .right) h0.2
    obtain ⟨ν, hν, h3⟩ := exists_eq_betaNumber (hσ .output) fun p ↦ (hx p).1
    have hwidth : ν.rowLen 0 ≤ (n - 2 * d).toNat := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hν]
        exact Nat.zero_le _
      · have h4 := (hx ⟨0, hd⟩).2
        rw [h3, YoungDiagram.betaNumber_def] at h4
        dsimp only at h4
        omega
    have hy : y = (fun
        | .left => fun p ↦ lam.betaNumber d p
        | .right => fun p ↦ μ.betaNumber d p
        | .output => fun p ↦ ν.betaNumber d p) := by
      ext h p
      cases h
      exacts [h1 p, h2 p, h3 p]
    rw [hy]
    exact (splitValue_betaNumber hlam hμ ((colLen_complement _ ν).trans (Nat.le_add_right d d))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (betaNumber_complement hn hwidth)).trans
        (rectangleCoefficient_betaNumber hn lam μ ν hlam hμ hwidth).symm
  · obtain ⟨h, h1⟩ : ∃ h, exponentSchur (y h) = 0 := by
      rw [not_and_or] at h0
      exact h0.elim (fun h ↦ ⟨_, ite_eq_right h⟩) fun h ↦ ⟨_, ite_eq_right h⟩
    rw [rectangleCoefficient, prod_eq_zero (mem_univ h) h1, map_zero]
    exact ite_eq_right h0

end Joined

section PowerSum

private theorem psum_mul_exponentSchur {x : Fin d → ℤ} (hx : ∀ p, 0 ≤ x p) (L : ℕ) :
    psum (Fin d) ℚ L * exponentSchur x = ∑ p, exponentSchur (x + Pi.single p (L : ℤ)) := by
  refine mul_left_cancel₀ (vandermonde_ne_zero d ℚ) ?_
  rw [mul_left_comm, vandermonde_mul_exponentSchur hx, psum_mul_alternant, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have h (q) : (x + Pi.single p (L : ℤ) : Fin d → ℤ) q = x q + if q = p then (L : ℤ) else 0 := by
    rw [Pi.add_apply, Pi.single_apply]
  rw [vandermonde_mul_exponentSchur fun q ↦ ?_]
  · congr 1
    ext q
    have := hx q
    rw [h, Function.update_apply]
    split_ifs with hq
    · subst hq; omega
    · rw [add_zero]
  · have := hx q
    rw [h]
    split_ifs <;> omega

/-- Raising one exponent of the output by `L` gives the same sum as lowering one exponent of the
inputs by `L`. -/
private theorem sum_exponentCoeff (e : Fin (d + d) → ℤ) {c : Fin (d + d) → ℤ} (hc : ∀ p, 0 ≤ c p)
    (L : ℕ) : ∑ i, exponentCoeff (e + Pi.single i (-L : ℤ)) c =
      ∑ i, exponentCoeff e (c + Pi.single i (L : ℤ)) := by
  have h (i j) : (e + Pi.single i (-L : ℤ) : Fin (d + d) → ℤ) j =
      e j + if j = i then (-L : ℤ) else 0 := by
    rw [Pi.add_apply, Pi.single_apply]
  by_cases he : ∀ i, 0 ≤ e i
  · simp only [exponentCoeff, ite_eq_left he]
    rw [← coeff_sum]
    simp only [splitPoly]
    rw [← sum_mul, ← psum_mul_exponentSchur hc, mul_assoc, ← splitPoly, psum, sum_mul, coeff_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [X_pow_eq_monomial, coeff_monomial_mul', one_mul]
    refine if_congr ?_ (congrArg _ ?_) rfl
    · rw [Finsupp.single_le_iff]
      refine ⟨fun h1 ↦ ?_, fun h1 j ↦ ?_⟩
      · have := h1 i
        rw [h, ite_eq_left rfl] at this
        change L ≤ (e i).toNat
        omega
      · have h2 := he j
        rw [h]
        split_ifs with hj
        · subst hj
          have h3 : L ≤ (e j).toNat := h1
          omega
        · omega
    · ext j
      change ((e + Pi.single i (-L : ℤ) : Fin (d + d) → ℤ) j).toNat =
        (e j).toNat - Finsupp.single i L j
      rw [h, Finsupp.single_apply, if_congr (eq_comm (a := i)) rfl rfl]
      split_ifs <;> omega
  · obtain ⟨j, hj⟩ := not_forall.mp he
    have h1 (i) : ¬ ∀ j, 0 ≤ (e + Pi.single i (-L : ℤ) : Fin (d + d) → ℤ) j := fun h1 ↦ hj <| by
      have := h1 j
      rw [h] at this
      split_ifs at this <;> omega
    simp only [exponentCoeff, ite_eq_right he, ite_eq_right (h1 _)]

private theorem append_add_single_left (a b : Fin d → ℤ) (p : Fin d) (x : ℤ) :
    Fin.append (a + Pi.single p x) b = Fin.append a b + Pi.single (Fin.castAdd d p) x := by
  ext i
  refine Fin.addCases (fun q ↦ ?_) (fun q ↦ ?_) i
  · simp [Pi.single_apply]
  · rw [Pi.add_apply, Fin.append_right, Fin.append_right, Pi.single_eq_of_ne, add_zero]
    simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
    omega

private theorem append_add_single_right (a b : Fin d → ℤ) (p : Fin d) (x : ℤ) :
    Fin.append a (b + Pi.single p x) = Fin.append a b + Pi.single (Fin.natAdd d p) x := by
  ext i
  refine Fin.addCases (fun q ↦ ?_) (fun q ↦ ?_) i
  · rw [Pi.add_apply, Fin.append_left, Fin.append_left, Pi.single_eq_of_ne, add_zero]
    simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
    omega
  · rw [Pi.add_apply, Fin.append_right, Fin.append_right, Pi.add_apply, Pi.single_apply,
      Pi.single_apply, if_congr (Fin.natAdd_inj d) rfl rfl]

private theorem moveExponent_self (τ : SplitIndex d → ℤ) (r : Role) (p : Fin (splitWidth d r))
    {a x : ℤ} (hx : roleSign r * a = x) :
    (fun q ↦ moveExponent τ ⟨r, p⟩ a ⟨r, q⟩) = (fun q ↦ τ ⟨r, q⟩) + Pi.single p x := by
  ext q
  have h : (⟨r, q⟩ : SplitIndex d) = ⟨r, p⟩ ↔ q = p := by simp
  rw [moveExponent, Pi.add_apply, Pi.add_apply, Pi.single_apply, Pi.single_apply, hx,
    if_congr h rfl rfl]

private theorem moveExponent_of_ne (τ : SplitIndex d → ℤ) (r r' : Role)
    (p : Fin (splitWidth d r)) (a : ℤ) (h : r' ≠ r := by decide) :
    (fun q ↦ moveExponent τ ⟨r, p⟩ a ⟨r', q⟩) = fun q ↦ τ ⟨r', q⟩ := by
  ext q
  rw [moveExponent, Pi.add_apply, Pi.single_eq_of_ne fun h1 ↦ h (congrArg Sigma.fst h1), add_zero]

/-- A power sum is the sum of the power sums in the two sets of variables. -/
theorem sum_splitValue_moveExponent {τ : SplitIndex d → ℤ} (hτ : ∀ p, 0 ≤ τ ⟨.output, p⟩) (L : ℕ) :
    ∑ q, roleSign q.1 * splitValue (moveExponent τ q (-L)) = 0 := by
  have h1 (p : Fin d) : splitValue (moveExponent τ ⟨.left, p⟩ (-L)) =
      exponentCoeff (inputs τ + Pi.single (Fin.castAdd d p) (-L : ℤ)) (output τ) := by
    rw [splitValue_eq]
    exact congrArg₂ _ ((congrArg₂ (Fin.append (m := d) (n := d))
      (moveExponent_self τ .left p (one_mul _)) (moveExponent_of_ne τ .left .right p _)).trans
        (append_add_single_left _ _ p _)) (moveExponent_of_ne τ .left .output p _)
  have h2 (p : Fin d) : splitValue (moveExponent τ ⟨.right, p⟩ (-L)) =
      exponentCoeff (inputs τ + Pi.single (Fin.natAdd d p) (-L : ℤ)) (output τ) := by
    rw [splitValue_eq]
    exact congrArg₂ _ ((congrArg₂ (Fin.append (m := d) (n := d))
      (moveExponent_of_ne τ .right .left p _) (moveExponent_self τ .right p (one_mul _))).trans
        (append_add_single_right _ _ p _)) (moveExponent_of_ne τ .right .output p _)
  have h3 (p : Fin (d + d)) : splitValue (moveExponent τ ⟨.output, p⟩ (-L)) =
      exponentCoeff (inputs τ) (output τ + Pi.single p (L : ℤ)) := by
    rw [splitValue_eq]
    exact congrArg₂ _ (congrArg₂ (Fin.append (m := d) (n := d))
      (moveExponent_of_ne τ .output .left p _) (moveExponent_of_ne τ .output .right p _))
        (moveExponent_self τ .output p (by simp [roleSign]))
  have h4 := sum_exponentCoeff (inputs τ) (c := output τ) hτ L
  rw [Fin.sum_univ_add, ← sum_congr rfl fun p _ ↦ h1 p, ← sum_congr rfl fun p _ ↦ h2 p,
    ← sum_congr rfl fun p _ ↦ h3 p] at h4
  rw [Fintype.sum_sigma, sum_role]
  simp only [roleSign, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, sum_neg_distrib]
  exact add_neg_eq_zero.mpr h4

end PowerSum

end QtSelection.ContentRule
