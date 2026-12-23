import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Invariants

/-!
# Polynomial invariants of a single-label stabilizer

View the two variables of the distinguished label as coefficients. The
stabilizer permutes the remaining labels freely, so their polarized power
sums generate the invariant algebra over this larger coefficient ring.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial

variable (S : Type u) [CommRing S] {n : ℕ} (i : OrderedLabel.{u} n)

/-- The polarized power sum over all labels other than `i`. -/
def stabilizerPowerSum (a b : ℕ) : OrderedCoordinateRing S n :=
  ∑ j ∈ Finset.univ.erase i, X (j, false) ^ a * X (j, true) ^ b

/-- Removing the distinguished label subtracts its corresponding monomial. -/
theorem stabilizerPowerSum_eq_sub (a b : ℕ) :
    stabilizerPowerSum S i a b =
      polarizedPowerSum S n a b - X (i, false) ^ a * X (i, true) ^ b := by
  apply eq_sub_of_add_eq
  exact Finset.sum_erase_add Finset.univ (fun j ↦ X (j, false) ^ a * X (j, true) ^ b)
    (Finset.mem_univ i)

/-- Any subalgebra containing the distinguished variables and the remaining-label power sums
contains every polynomial invariant under the label stabilizer. -/
theorem orderedStabilizerInvariant_mem_of_powerSums [Algebra ℚ S]
    (B : Subalgebra S (OrderedCoordinateRing S n)) (hX : ∀ b : Bool, X (i, b) ∈ B)
    (hS : ∀ a b : ℕ, stabilizerPowerSum S i a b ∈ B) (f : OrderedCoordinateRing S n)
    (hf : ∀ σ : Equiv.Perm (OrderedLabel.{u} n), σ i = i →
      rename (fun v : OrderedLabel.{u} n × Bool ↦ (σ v.1, v.2)) f = f) : f ∈ B := by
  classical
  let Other := {j : OrderedLabel.{u} n // j ≠ i}
  let m := Fintype.card Other
  let e : OrderedLabel.{u} m ≃ Other := Equiv.ulift.trans (Fintype.equivFin Other).symm
  let A := MvPolynomial Bool S
  let P := OrderedCoordinateRing A m
  let coefficient : A →ₐ[S] OrderedCoordinateRing S n := aeval (fun b : Bool ↦ X (i, b))
  let classify : OrderedCoordinateRing S n →ₐ[S] P := aeval (fun v : OrderedLabel.{u} n × Bool ↦
    if h : v.1 ≠ i then X (e.symm ⟨v.1, h⟩, v.2) else C (X v.2))
  let flatten : P →+* OrderedCoordinateRing S n := eval₂Hom coefficient.toRingHom
    (fun v : OrderedLabel.{u} m × Bool ↦ X ((e v.1).val, v.2))
  have hcoeffC (a : S) : coefficient (C a) = C a := aeval_C _ _
  have hcoeffX (b : Bool) : coefficient (X b) = X (i, b) := aeval_X _ _
  have hflatC (a : A) : flatten (C a) = coefficient a := eval₂Hom_C _ _ _
  have hflatX (v : OrderedLabel.{u} m × Bool) : flatten (X v) = X ((e v.1).val, v.2) :=
    eval₂Hom_X' _ _ _
  have hclassC (a : S) : classify (C a) = C (C a) :=
    (aeval_C _ a).trans (IsScalarTower.algebraMap_apply S A P a)
  have hleft : flatten.comp classify.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change flatten (classify (C a)) = C a
      rw [hclassC, hflatC, hcoeffC]
    · rintro ⟨j, b⟩
      change flatten (classify (X (j, b))) = X (j, b)
      by_cases h : j ≠ i
      · simp only [classify, aeval_X, dite_eq_left h, hflatX, Equiv.apply_symm_apply]
      · obtain rfl := not_ne_iff.mp h
        simp only [classify, aeval_X, ne_eq, not_true_eq_false, ↓reduceDIte, hflatC, hcoeffX]
  have hcoeff (a : A) : coefficient a ∈ B := by
    induction a using MvPolynomial.induction_on with
    | C c =>
        rw [hcoeffC]
        exact B.algebraMap_mem c
    | add a b ha hb => simpa only [map_add] using B.add_mem ha hb
    | mul_X a b ha =>
        rw [map_mul, hcoeffX]
        exact B.mul_mem ha (hX b)
  let C₀ : Subalgebra A P :=
    { carrier := {p | flatten p ∈ B}
      zero_mem' := by
        change flatten 0 ∈ B
        rw [map_zero]
        exact B.zero_mem
      one_mem' := by
        change flatten 1 ∈ B
        rw [map_one]
        exact B.one_mem
      add_mem' := by
        intro p q hp hq
        change flatten (p + q) ∈ B
        rw [map_add]
        exact B.add_mem hp hq
      mul_mem' := by
        intro p q hp hq
        change flatten (p * q) ∈ B
        rw [map_mul]
        exact B.mul_mem hp hq
      algebraMap_mem' := by
        intro a
        change flatten (C a) ∈ B
        rw [hflatC]
        exact hcoeff a }
  have hpower (a b : ℕ) : flatten (polarizedPowerSum A m a b) = stabilizerPowerSum S i a b := by
    let w (j : OrderedLabel.{u} n) : OrderedCoordinateRing S n := X (j, false) ^ a * X (j, true) ^ b
    rw [polarizedPowerSum, map_sum]
    calc
      _ = ∑ j : OrderedLabel.{u} m, w (e j).val := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [map_mul, map_pow, hflatX, w]
      _ = ∑ j : Other, w j.val := e.sum_comp (fun j ↦ w j.val)
      _ = _ := (Finset.sum_subtype (Finset.univ.erase i) (fun j ↦ by simp) w).symm
  have hinvariant (τ : Equiv.Perm (OrderedLabel.{u} m)) :
      rename (fun p : OrderedLabel.{u} m × Bool ↦ (τ p.1, p.2)) (classify f) = classify f := by
    let σ := τ.extendDomain e
    have hi : σ i = i := τ.extendDomain_apply_not_subtype e (not_not.mpr rfl)
    have hcomp : ((rename (R := A) (fun p : OrderedLabel.{u} m × Bool ↦ (τ p.1, p.2))).restrictScalars S).comp
        classify = classify.comp (rename (fun p : OrderedLabel.{u} n × Bool ↦ (σ p.1, p.2))) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨j, b⟩
      change rename (fun p : OrderedLabel.{u} m × Bool ↦ (τ p.1, p.2)) (classify (X (j, b))) =
        classify (rename (fun p : OrderedLabel.{u} n × Bool ↦ (σ p.1, p.2)) (X (j, b)))
      by_cases h : j ≠ i
      · have hσ : σ j = (e (τ (e.symm ⟨j, h⟩))).val := τ.extendDomain_apply_subtype e h
        have hj : σ j ≠ i := hσ ▸ (e (τ (e.symm ⟨j, h⟩))).property
        have hj' : (⟨σ j, hj⟩ : Other) = e (τ (e.symm ⟨j, h⟩)) := Subtype.ext hσ
        simp only [classify, aeval_X, dite_eq_left h, rename_X, dite_eq_left hj, hj', Equiv.symm_apply_apply]
      · obtain rfl := not_ne_iff.mp h
        simp only [classify, aeval_X, ne_eq, not_true_eq_false, ↓reduceDIte, rename_C, rename_X, hi]
    exact (DFunLike.congr_fun hcomp f).trans (congrArg classify (hf σ hi))
  have hmem : classify f ∈ C₀ := invariant_mem_of_powerSums A C₀
    (fun a b ↦ by
      change flatten (polarizedPowerSum A m a b) ∈ B
      rw [hpower]
      exact hS a b)
    (classify f) hinvariant
  have he : flatten (classify f) = f := DFunLike.congr_fun hleft f
  exact he ▸ (show flatten (classify f) ∈ B from hmem)

/-- The full polarized power sums can be used in place of the sums over the other labels. -/
theorem orderedStabilizerInvariant_mem_of_fullPowerSums [Algebra ℚ S]
    (B : Subalgebra S (OrderedCoordinateRing S n)) (hX : ∀ b : Bool, X (i, b) ∈ B)
    (hS : ∀ a b : ℕ, polarizedPowerSum S n a b ∈ B) (f : OrderedCoordinateRing S n)
    (hf : ∀ σ : Equiv.Perm (OrderedLabel.{u} n), σ i = i →
      rename (fun v : OrderedLabel.{u} n × Bool ↦ (σ v.1, v.2)) f = f) : f ∈ B := by
  apply orderedStabilizerInvariant_mem_of_powerSums S i B hX _ f hf
  intro a b
  rw [stabilizerPowerSum_eq_sub]
  exact B.sub_mem (hS a b) (B.mul_mem (B.pow_mem (hX false) a) (B.pow_mem (hX true) b))

end QtSelection.Geometry.MonomialChart.Atlas
