import QtSelection.LR.Horn.IndexSets.Blocks
import QtSelection.LR.Schur
import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Group.PiLex

/-! # Schur polynomials of rectangular complements -/

namespace QtSelection.LR.Horn

open MvPolynomial TauCeti

/-- Exponents of a Laurent monomial. The lexicographic order supplies the
ordered additive domain used in cancellation. -/
abbrev LaurentExponent (n : ℕ) := Lex (Fin n → ℤ)

/-- Laurent polynomials in the finite alphabet. -/
abbrev SchurLaurent (n : ℕ) := AddMonoidAlgebra ℚ (LaurentExponent n)

private def exponentCast (n : ℕ) : (Fin n →₀ ℕ) →+ LaurentExponent n where
  toFun e := toLex fun i => (e i : ℤ)
  map_zero' := rfl
  map_add' _ _ := by
    apply ofLex.injective
    funext i
    exact Int.natCast_add _ _

private theorem exponentCast_injective (n : ℕ) : Function.Injective (exponentCast n) := by
  intro p q h
  ext i
  have he := congrFun (congrArg ofLex h) i
  exact Int.ofNat_inj.mp he

/-- View an ordinary polynomial as a Laurent polynomial. -/
noncomputable def toLaurent (n : ℕ) : MvPolynomial (Fin n) ℚ →+* SchurLaurent n :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (exponentCast n)

theorem toLaurent_injective (n : ℕ) : Function.Injective (toLaurent n) :=
  AddMonoidAlgebra.mapDomain_injective (exponentCast_injective n)

/-- Replace each variable by its inverse. -/
noncomputable def invertLaurent (n : ℕ) : SchurLaurent n ≃+* SchurLaurent n :=
  AddMonoidAlgebra.mapDomainRingEquiv ℚ (AddEquiv.neg (LaurentExponent n))

/-- A power of the product of all variables. -/
noncomputable def fullMonomial (n : ℕ) (h : ℤ) : SchurLaurent n :=
  AddMonoidAlgebra.single (toLex fun _ => h) 1

theorem fullMonomial_add (n : ℕ) (h k : ℤ) :
    fullMonomial n (h + k) = fullMonomial n h * fullMonomial n k := by
  simp only [fullMonomial, AddMonoidAlgebra.single_mul_single, mul_one]
  rfl

private theorem toLaurent_alternant_sum {n : ℕ} (a : Fin n → ℕ) :
    toLaurent n (alternant (Fin n) ℚ a) =
      ∑ τ : Equiv.Perm (Fin n), AddMonoidAlgebra.single
        (toLex (fun i => (a (τ.symm i) : ℤ))) ((Equiv.Perm.sign τ : ℤ) : ℚ) := by
  rw [alternant_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro τ _
  have hprod : ∏ j : Fin n, (X (τ j) : MvPolynomial (Fin n) ℚ) ^ a j =
      ∏ i : Fin n, X i ^ a (τ.symm i) := by
    rw [← Equiv.prod_comp τ (fun i => (X i : MvPolynomial (Fin n) ℚ) ^ a (τ.symm i))]
    simp
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : ℚ →+* MvPolynomial (Fin n) ℚ),
    hprod, MvPolynomial.prod_X_pow, MvPolynomial.C_mul_monomial, mul_one]
  change AddMonoidAlgebra.mapDomain (exponentCast n)
    (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  apply ofLex.injective
  funext i
  change ((Finsupp.indicator Finset.univ (fun j _ => a (τ.symm j)) i : ℕ) : ℤ) = _
  simp

private theorem toLaurent_alternant_reciprocal {n : ℕ} (a : Fin n → ℕ) (h : ℕ)
    (ha : ∀ i, a i ≤ h) :
    toLaurent n (alternant (Fin n) ℚ (fun i => h - a i)) =
      fullMonomial n (h : ℤ) * invertLaurent n (toLaurent n (alternant (Fin n) ℚ a)) := by
  rw [toLaurent_alternant_sum, toLaurent_alternant_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [invertLaurent, AddMonoidAlgebra.mapDomainRingEquiv_single, fullMonomial,
    AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  apply ofLex.injective
  funext i
  change ((h - a (τ.symm i) : ℕ) : ℤ) = (h : ℤ) + -((a (τ.symm i) : ℕ) : ℤ)
  have hle := ha (τ.symm i)
  omega

private theorem toLaurent_alternant_reverse_reciprocal {n : ℕ} (a : Fin n → ℕ) (h : ℕ)
    (ha : ∀ i, a i ≤ h) :
    toLaurent n (alternant (Fin n) ℚ (fun i => h - a i.rev)) =
      (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : SchurLaurent n)) *
        (fullMonomial n (h : ℤ) * invertLaurent n (toLaurent n (alternant (Fin n) ℚ a))) := by
  let b : Fin n → ℕ := fun i => h - a i
  change toLaurent n (alternant (Fin n) ℚ (b ∘ Fin.revPerm)) = _
  rw [alternant_comp_perm, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast,
    toLaurent_alternant_reciprocal a h ha]

private theorem colLen_rectangularComplement_le (n h : ℕ) (μ : YoungDiagram) :
    (rectangularComplement n h μ).colLen 0 ≤ n := by
  by_contra! hle
  have hc : (n, 0) ∈ rectangularComplement n h μ :=
    YoungDiagram.mem_iff_lt_colLen.mpr hle
  obtain ⟨hn, _, _⟩ := (mem_rectangularComplement μ).mp hc
  omega

theorem betaNumber_rectangularComplement {n h : ℕ} (μ : YoungDiagram)
    (hwidth : μ.rowLen 0 ≤ h) (i : Fin n) :
    (rectangularComplement n h μ).betaNumber n i =
      h + (n - 1) - μ.betaNumber n i.rev := by
  have hrow := (μ.rowLen_anti 0 i.rev.val (Nat.zero_le _)).trans hwidth
  rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def, rowLen_rectangularComplement]
  simp only [Fin.val_rev] at hrow ⊢
  have hi := i.isLt
  omega

private theorem betaNumber_le {n h : ℕ} (μ : YoungDiagram) (hwidth : μ.rowLen 0 ≤ h)
    (i : Fin n) : μ.betaNumber n i ≤ h + (n - 1) := by
  have hrow := (μ.rowLen_anti 0 i.val (Nat.zero_le _)).trans hwidth
  rw [YoungDiagram.betaNumber_def]
  omega

private noncomputable def vandermonde (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  alternant (Fin n) ℚ fun i => n - 1 - (i : ℕ)

private def reverseSign (n : ℕ) : ℤ :=
  (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ)

private theorem toLaurent_vandermonde_reciprocal (n : ℕ) :
    toLaurent n (vandermonde n) = (reverseSign n : SchurLaurent n) *
      (fullMonomial n ((n - 1 : ℕ) : ℤ) * invertLaurent n (toLaurent n (vandermonde n))) := by
  have hreverse : (fun i : Fin n => n - 1 - (i : ℕ)) =
      (fun i : Fin n => n - 1 - (n - 1 - (i.rev : ℕ))) := by
    funext i
    have hi := i.isLt
    simp only [Fin.val_rev]
    omega
  have he := toLaurent_alternant_reverse_reciprocal
    (fun i : Fin n => n - 1 - (i : ℕ)) (n - 1) (fun i => Nat.sub_le _ _)
  rwa [← hreverse] at he

/-- The Schur polynomial of the half-turned rectangular complement is the
Schur polynomial at inverse variables times the rectangle's full monomial. -/
theorem toLaurent_schur_rectangularComplement {n h : ℕ} (μ : YoungDiagram)
    (hheight : μ.colLen 0 ≤ n) (hwidth : μ.rowLen 0 ≤ h) :
    toLaurent n (diagramSchurPoly n ℚ (rectangularComplement n h μ)) =
      fullMonomial n (h : ℤ) * invertLaurent n (toLaurent n (diagramSchurPoly n ℚ μ)) := by
  have hnon : toLaurent n (vandermonde n) ≠ 0 := by
    exact (map_ne_zero_iff _ (toLaurent_injective n)).mpr
      (alternant_ne_zero_of_injective (R := ℚ) (injective_staircase n))
  apply mul_right_cancel₀ hnon
  rw [← map_mul, show diagramSchurPoly n ℚ (rectangularComplement n h μ) * vandermonde n =
      alternant (Fin n) ℚ (fun j => (rectangularComplement n h μ).betaNumber n j) from
    diagramSchurPoly_mul_alternant n _ (colLen_rectangularComplement_le n h μ)]
  have hbeta : (fun j : Fin n => (rectangularComplement n h μ).betaNumber n j) =
      fun j : Fin n => h + (n - 1) - μ.betaNumber n j.rev :=
    funext (betaNumber_rectangularComplement μ hwidth)
  rw [hbeta, toLaurent_alternant_reverse_reciprocal _ _ (betaNumber_le μ hwidth)]
  rw [← diagramSchurPoly_mul_alternant n μ hheight, map_mul, map_mul]
  conv_rhs => rw [toLaurent_vandermonde_reciprocal]
  unfold reverseSign
  unfold vandermonde
  rw [Nat.cast_add, fullMonomial_add]
  ring

private noncomputable def betaMonomial {n : ℕ} (ν : YoungDiagram) (perm : Equiv.Perm (Fin n)) :
    Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => ν.betaNumber n (perm i)

@[simp] private theorem betaMonomial_apply {n : ℕ} (ν : YoungDiagram)
    (perm : Equiv.Perm (Fin n)) (i : Fin n) :
    betaMonomial ν perm i = ν.betaNumber n (perm i) := by
  simp [betaMonomial]

private theorem eq_of_betaNumber_eq {n : ℕ} {ν ρ : YoungDiagram}
    (hν : ν.colLen 0 ≤ n) (hρ : ρ.colLen 0 ≤ n)
    (h : (fun i : Fin n => ν.betaNumber n i) = fun i : Fin n => ρ.betaNumber n i) :
    ν = ρ := by
  apply YoungDiagram.rowLen_injective
  funext i
  by_cases hi : i < n
  · have he := congrFun h ⟨i, hi⟩
    simp only [YoungDiagram.betaNumber_def] at he
    omega
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hν.trans (le_of_not_gt hi)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hρ.trans (le_of_not_gt hi))]

noncomputable local instance : DecidableEq YoungDiagram := Classical.decEq _

/-- A beta monomial for one shape reads only that shape's alternant in a Schur expansion. -/
private theorem coeff_alternant_betaMonomial {n : ℕ} (ν ρ : YoungDiagram)
    (hν : ν.colLen 0 ≤ n) (hρ : ρ.colLen 0 ≤ n) (perm : Equiv.Perm (Fin n)) :
    (alternant (Fin n) ℚ (fun i => ρ.betaNumber n i)).coeff (betaMonomial ν perm) =
      if ρ = ν then ((Equiv.Perm.sign perm : ℤ) : ℚ) else 0 := by
  classical
  by_cases heq : ρ = ν
  · subst ρ
    simpa only [ite_true, betaMonomial, Function.comp_def] using
      coeff_alternant_of_injective (R := ℚ) (ν.strictAnti_betaNumber n).injective perm
  · rw [ite_eq_right heq, coeff_alternant]
    apply Finset.sum_eq_zero
    intro τ hτ
    have hp := (Finset.mem_filter.mp hτ).2
    have hcomp :
        ((fun i : Fin n => ν.betaNumber n i) ∘ perm) ∘ τ =
          fun i : Fin n => ρ.betaNumber n i := by
      funext i
      simpa only [betaMonomial_apply, Function.comp_apply] using congrFun hp i
    have hrange : Set.range (fun i : Fin n => ν.betaNumber n i) =
        Set.range (fun i : Fin n => ρ.betaNumber n i) := by
      rw [← hcomp, τ.surjective.range_comp, perm.surjective.range_comp]
    have hbeta := (ν.strictAnti_betaNumber n).range_inj_of_wellFoundedGT
      (ρ.strictAnti_betaNumber n)
    exact (heq (eq_of_betaNumber_eq hν hρ (hbeta.mp hrange)).symm).elim

private noncomputable def alternatingSchurProduct (n : ℕ) (lam μ : YoungDiagram) :
    MvPolynomial (Fin n) ℚ :=
  diagramSchurPoly n ℚ lam * diagramSchurPoly n ℚ μ * vandermonde n

private theorem coeff_alternatingSchurProduct {n : ℕ} (lam μ ν : YoungDiagram)
    (hν : ν.colLen 0 ≤ n) (perm : Equiv.Perm (Fin n)) :
    (alternatingSchurProduct n lam μ).coeff (betaMonomial ν perm) =
      ((Equiv.Perm.sign perm : ℤ) : ℚ) * (coefficient lam μ ν : ℚ) := by
  classical
  let ρ (p : {p : (lam.card + μ.card).Partition // (YoungDiagram.ofPartition p).colLen 0 ≤ n}) :=
    YoungDiagram.ofPartition p.1
  have hs :
      (alternatingSchurProduct n lam μ).coeff (betaMonomial ν perm) =
        ∑ p : {p : (lam.card + μ.card).Partition // (YoungDiagram.ofPartition p).colLen 0 ≤ n},
          (coefficient lam μ (ρ p) : ℚ) *
            (if ρ p = ν then ((Equiv.Perm.sign perm : ℤ) : ℚ) else 0) := by
    unfold alternatingSchurProduct
    rw [diagramSchurPoly_mul_eq_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [nsmul_eq_mul, mul_assoc, show diagramSchurPoly n ℚ (ρ p) * vandermonde n =
        alternant (Fin n) ℚ (fun i => (ρ p).betaNumber n i) from
      diagramSchurPoly_mul_alternant n (ρ p) p.2]
    rw [← map_natCast (C : ℚ →+* MvPolynomial (Fin n) ℚ), MvPolynomial.coeff_C_mul,
      coeff_alternant_betaMonomial ν (ρ p) hν p.2 perm]
  rw [hs]
  by_cases hdeg : ν.card = lam.card + μ.card
  · let target : {p : (lam.card + μ.card).Partition //
        (YoungDiagram.ofPartition p).colLen 0 ≤ n} :=
        ⟨ν.toPartition hdeg, by rwa [YoungDiagram.ofPartition_toPartition]⟩
    have ht : ρ target = ν := YoungDiagram.ofPartition_toPartition hdeg
    rw [Finset.sum_eq_single target]
    · simp [ht, mul_comm]
    · intro i _ hi
      have he : ρ i ≠ ν := by
        intro he
        apply hi
        apply Subtype.ext
        have he' : YoungDiagram.ofPartition i.1 = YoungDiagram.ofPartition target.1 :=
          he.trans ht.symm
        exact YoungDiagram.equivPartition.symm.injective (Subtype.ext he')
      simp [he]
    · simp
  · rw [coefficient_eq_zero_of_card_ne hdeg]
    simp only [Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    have he : ρ i ≠ ν := fun he => hdeg (he ▸ YoungDiagram.card_ofPartition i.1)
    simp [he]

private theorem coeff_toLaurent {n : ℕ} (p : MvPolynomial (Fin n) ℚ) (d : Fin n →₀ ℕ) :
    (toLaurent n p).coeff (exponentCast n d) = p.coeff d := by
  change (AddMonoidAlgebra.mapDomain (exponentCast n) p).coeff _ = p.coeff d
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective (exponentCast_injective n)]

private theorem coeff_intCast_mul {n : ℕ} (m : ℤ) (p : SchurLaurent n) (d : LaurentExponent n) :
    ((m : SchurLaurent n) * p).coeff d = (m : ℚ) * p.coeff d := by
  have hm : (m : SchurLaurent n) = AddMonoidAlgebra.single 0 (m : ℚ) :=
    (map_intCast (AddMonoidAlgebra.singleZeroRingHom : ℚ →+* SchurLaurent n) m).symm
  rw [hm, AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]

private theorem coeff_fullMonomial_invert {n : ℕ} (p : MvPolynomial (Fin n) ℚ)
    (H : ℤ) (d e : Fin n →₀ ℕ) (he : ∀ i, (e i : ℤ) = H - (d i : ℤ)) :
    (fullMonomial n H * invertLaurent n (toLaurent n p)).coeff (exponentCast n e) =
      p.coeff d := by
  rw [fullMonomial, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, invertLaurent,
    AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply, ← coeff_toLaurent p d]
  congr 1
  apply ofLex.injective
  funext i
  change -(-H + (e i : ℤ)) = (d i : ℤ)
  rw [he]
  ring

private theorem toLaurent_alternatingSchurProduct_rectangularComplement {n h k : ℕ}
    (lam mu : YoungDiagram) (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n)
    (hlamW : lam.rowLen 0 ≤ h) (hmuW : mu.rowLen 0 ≤ k) :
    toLaurent n (alternatingSchurProduct n (rectangularComplement n h lam)
        (rectangularComplement n k mu)) =
      (reverseSign n : SchurLaurent n) *
        (fullMonomial n (((h + k + (n - 1)) : ℕ) : ℤ) *
          invertLaurent n (toLaurent n (alternatingSchurProduct n lam mu))) := by
  unfold alternatingSchurProduct
  simp only [map_mul]
  rw [toLaurent_schur_rectangularComplement _ hlam hlamW,
    toLaurent_schur_rectangularComplement _ hmu hmuW]
  conv_lhs => rw [toLaurent_vandermonde_reciprocal]
  simp only [Nat.cast_add, fullMonomial_add]
  ring

private theorem reverseSign_mul_self (n : ℕ) :
    (reverseSign n : ℚ) * (reverseSign n : ℚ) = 1 := by
  rw [← Int.cast_mul]
  have hrev : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    apply Equiv.ext
    intro i
    exact Fin.rev_rev i
  have he : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) *
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by
    rw [← Equiv.Perm.sign_mul, hrev, Equiv.Perm.sign_one]
  have hz : reverseSign n * reverseSign n = 1 := congrArg Units.val he
  rw [hz, Int.cast_one]

/-- Rectangular complementation of the inputs and output preserves the actual
Littlewood–Richardson coefficient. The output rectangle has the sum of the
input widths and the common height. -/
theorem coefficient_rectangularComplement {n h k : ℕ} (lam mu nu : YoungDiagram)
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n)
    (hlamW : lam.rowLen 0 ≤ h) (hmuW : mu.rowLen 0 ≤ k) (hnuW : nu.rowLen 0 ≤ h + k) :
    coefficient (rectangularComplement n h lam) (rectangularComplement n k mu)
      (rectangularComplement n (h + k) nu) = coefficient lam mu nu := by
  let target := rectangularComplement n (h + k) nu
  let e : Fin n →₀ ℕ := betaMonomial target 1
  let d : Fin n →₀ ℕ := betaMonomial nu Fin.revPerm
  let H : ℤ := ((h + k + (n - 1) : ℕ) : ℤ)
  have hdegrees : ∀ i, (e i : ℤ) = H - (d i : ℤ) := by
    intro i
    dsimp [e, d]
    rw [betaMonomial_apply, betaMonomial_apply]
    change ((rectangularComplement n (h + k) nu).betaNumber n i : ℤ) =
      ((h + k + (n - 1) : ℕ) : ℤ) - (nu.betaNumber n i.rev : ℤ)
    rw [betaNumber_rectangularComplement nu hnuW]
    have hb := betaNumber_le nu hnuW i.rev
    omega
  have hcoeff := congrArg (fun p : SchurLaurent n => p.coeff (exponentCast n e))
    (toLaurent_alternatingSchurProduct_rectangularComplement lam mu hlam hmu hlamW hmuW)
  change (toLaurent n (alternatingSchurProduct n (rectangularComplement n h lam)
      (rectangularComplement n k mu))).coeff (exponentCast n e) =
      ((reverseSign n : SchurLaurent n) * (fullMonomial n H *
        invertLaurent n (toLaurent n (alternatingSchurProduct n lam mu)))).coeff
          (exponentCast n e) at hcoeff
  rw [coeff_toLaurent, coeff_intCast_mul, coeff_fullMonomial_invert _ H d e hdegrees] at hcoeff
  change (alternatingSchurProduct n (rectangularComplement n h lam)
    (rectangularComplement n k mu)).coeff (betaMonomial target 1) =
      (reverseSign n : ℚ) *
        (alternatingSchurProduct n lam mu).coeff (betaMonomial nu Fin.revPerm) at hcoeff
  rw [coeff_alternatingSchurProduct _ _ target (colLen_rectangularComplement_le n (h + k) nu),
    coeff_alternatingSchurProduct _ _ nu hnu] at hcoeff
  change _ = (reverseSign n : ℚ) * ((reverseSign n : ℚ) * (coefficient lam mu nu : ℚ)) at hcoeff
  rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
    ← mul_assoc, reverseSign_mul_self, one_mul] at hcoeff
  exact_mod_cast hcoeff

private theorem rowLen_pi_le {g : ℕ} (X : Finset (Fin g)) : (pi X).rowLen 0 ≤ Xᶜ.card := by
  by_contra! h
  have hc : (0, Xᶜ.card) ∈ pi X := YoungDiagram.mem_iff_lt_rowLen.mpr h
  obtain ⟨_, hcol, _⟩ := (mem_pi X).mp hc
  omega

/-- The complemented index sets have the coefficient of the three original
transposed diagrams. -/
theorem coefficient_twoBlockComplements_transposed {r₁ r₂ : ℕ}
    (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁ + r₂)))
    (hK : K.card = I.card + J.card) :
    coefficient (pi (padRight (appendChosen Iᶜ (r₂ - J.card)) J.card))
        (pi (padRight (appendChosen Jᶜ (r₁ - I.card)) I.card)) (pi Kᶜ) =
      coefficient (pi I).transpose (pi J).transpose (pi K).transpose := by
  let t := r₁ + r₂ - I.card - J.card
  obtain ⟨hI, hJ, hL⟩ := twoBlockComplement_shapes I J K hK
  rw [hI, hJ, hL]
  obtain ⟨hIc, hJc, hKc⟩ := card_twoBlockComplements I J K hK
  change (appendChosen Iᶜ (r₂ - J.card)).card = t at hIc
  change (appendChosen Jᶜ (r₁ - I.card)).card = t at hJc
  change Kᶜ.card = t at hKc
  rw [card_appendChosen] at hIc hJc
  refine coefficient_rectangularComplement _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [YoungDiagram.colLen_transpose]
    exact (rowLen_pi_le I).trans (by omega)
  · rw [YoungDiagram.colLen_transpose]
    exact (rowLen_pi_le J).trans (by omega)
  · rw [YoungDiagram.colLen_transpose]
    exact (rowLen_pi_le K).trans hKc.le
  · rw [YoungDiagram.rowLen_transpose]
    exact pi_colLen_zero_le I
  · rw [YoungDiagram.rowLen_transpose]
    exact pi_colLen_zero_le J
  · rw [YoungDiagram.rowLen_transpose, ← hK]
    exact pi_colLen_zero_le K

end QtSelection.LR.Horn
