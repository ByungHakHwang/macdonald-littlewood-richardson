import QtSelection.Geometry.Polygraph.HomogeneousComponents
import QtSelection.Geometry.Polygraph.RankTwoBoundaryPreimage
import QtSelection.Geometry.Polygraph.RankTwoGrading

/-!
# Spanning the whole vertical-origin fibre by the rank-two polynomials

After applying the second-axis spanning theorem twice, the remaining term is
divisible by `x₁ x₂` with lower horizontal degree. The recursion in Haiman's
equation (93) puts this term back in the span.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (R : Type u) [CommRing R] {l : ℕ}

local notation "P" => AmbientRing R (Fin 2) (Fin l)
local notation "S" => ZeroVerticalQuotient R l
local notation "φ" => zeroVerticalQuotientMap (l := l) R
local notation "x₁" => x R (Fin l) 0
local notation "x₂" => x R (Fin l) 1

/-- Weight one for each horizontal variable and zero for each vertical variable. -/
def horizontalDegreeWeight (b : Bool) : ℕ := if b then 0 else 1

/-- The horizontal degree on the rank-two ambient variables. -/
abbrev horizontalWeight (l : ℕ) := ambientAxisWeight (Fin 2) (Fin l) horizontalDegreeWeight

local notation "ω" => horizontalWeight l
local notation "H" => weightedHomogeneousComponent ω

private theorem weight_preserves_first (d : ((Fin 2 × Bool) ⊕ (Fin l × Bool)) →₀ ℕ) :
    (Finsupp.weight bidegreeWeight d).1 = Finsupp.weight ω d := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum]
  apply Finset.sum_congr rfl
  rintro (⟨i, b⟩ | ⟨i, b⟩) _ <;> cases b <;> rfl

/-- The rank-two polynomial has horizontal degree `e₁ + e₂`. -/
theorem basisPolynomial_horizontalDegree (f : Fin l → Fin 2) (e₁ e₂ : ℕ) :
    (basisPolynomial R f e₁ e₂).IsWeightedHomogeneous ω (e₁ + e₂) := by
  intro d hd
  rw [← weight_preserves_first]
  exact congrArg Prod.fst (basisPolynomial_bidegree R f e₁ e₂ hd)

private theorem secondAxisPolynomial_horizontalDegree (f : Fin l → Fin 2) (h : ℕ) :
    (secondAxisPolynomial R f h).IsWeightedHomogeneous ω h := by
  simpa using basisPolynomial_horizontalDegree R f 0 h

private theorem exchangeCoordinates_horizontalDegree {p : P} (d : ℕ)
    (hp : p.IsWeightedHomogeneous ω d) : (exchangeCoordinates R p).IsWeightedHomogeneous ω d := by
  have he : ω ∘ exchangeVariables = ω := by
    funext s
    rcases s with ⟨i, b⟩ | ⟨i, b⟩ <;> rfl
  have hComp : H d (exchangeCoordinates R p) = exchangeCoordinates R (H d p) := by
    change H d (rename exchangeVariables p) = rename exchangeVariables (H d p)
    rw [weightedHomogeneousComponent_rename, he]
  rw [hp.weightedHomogeneousComponent_same] at hComp
  rw [← hComp]
  exact weightedHomogeneousComponent_mem ω _ d

private theorem horizontalComponent_mem_secondAxisAmbientSpan {p : P} (d : ℕ)
    (hp : p ∈ secondAxisAmbientSpan R l) : H d p ∈ secondAxisAmbientSpan R l := by
  have hLe : secondAxisAmbientSpan R l ≤ (secondAxisAmbientSpan R l).comap (H d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f, e⟩, rfl⟩
    change H d (secondAxisPolynomial R f e) ∈ secondAxisAmbientSpan R l
    by_cases h : d = e
    · subst d
      rw [(secondAxisPolynomial_horizontalDegree R f e).weightedHomogeneousComponent_same]
      exact Submodule.subset_span ⟨(f, e), rfl⟩
    · rw [(secondAxisPolynomial_horizontalDegree R f e).weightedHomogeneousComponent_ne d h]
      exact Submodule.zero_mem _
  exact hLe hp

attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem zeroVerticalIdeal_horizontalHomogeneous :
    (zeroVerticalIdeal R l).IsHomogeneous (weightedHomogeneousSubmodule R ω) := by
  apply (relations_isHomogeneous R (Fin 2) (Fin l) horizontalDegreeWeight).sup
  apply Ideal.homogeneous_span
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact ⟨0, isWeightedHomogeneous_X R ω (.inl (0, true))⟩
  · exact ⟨0, isWeightedHomogeneous_X R ω (.inl (1, true))⟩

private theorem exists_secondAxisHomogeneousLift (p : P) (d : ℕ)
    (hp : p.IsWeightedHomogeneous ω d) :
    ∃ q ∈ secondAxisAmbientSpan R l, ∃ t : P,
      t.IsWeightedHomogeneous ω (d - 1) ∧ (d = 0 → t = 0) ∧ φ p = φ q + φ x₁ * φ t := by
  obtain ⟨q, hq, j, hj, u, hu⟩ := exists_secondAxisAmbientLift R p
  let t : P := if d = 0 then 0 else H (d - 1) u
  have ht : t.IsWeightedHomogeneous ω (d - 1) := by
    unfold t
    split
    · exact isWeightedHomogeneous_zero R ω _
    · exact weightedHomogeneousComponent_mem ω u _
  have hxu : H d (x₁ * u) = x₁ * t := by
    cases d with
    | zero =>
      have hW : 0 < ω (.inl (0, false)) := Nat.zero_lt_one
      have h := weightedHomogeneousComponent_mul_X_eq_zero (R := R) ω 0 (.inl (0, false)) hW u
      simpa [t] using h
    | succ d =>
      have h := weightedHomogeneousComponent_mul_X ω d (.inl (0, false)) u
      simpa [t, horizontalDegreeWeight, ambientAxisWeight, orderedAxisWeight] using h
  have hEq := congrArg (H d) hu
  rw [map_sub, map_add, hp.weightedHomogeneousComponent_same, hxu] at hEq
  have hj' : φ (H d j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (weightedHomogeneousComponent_mem_of_mem R ω (zeroVerticalIdeal_horizontalHomogeneous R) hj d)
  have hPhi := congrArg φ hEq
  simp only [map_sub, map_add, map_mul, hj', zero_add] at hPhi
  have he := sub_eq_iff_eq_add.mp hPhi
  exact ⟨H d q, horizontalComponent_mem_secondAxisAmbientSpan R d hq, t, ht, fun hd ↦ by simp [t, hd],
    by simpa [add_comm] using he⟩

/-- Indices of the canonical family of polynomials. -/
abbrev BasisIndex (l : ℕ) := (Fin l → Fin 2) × ℕ × ℕ

/-- The indexed rank-two family in the actual polygraph. -/
def basisFamily (t : BasisIndex l) : CoordinateRing R (Fin 2) (Fin l) :=
  basisElement R t.1 t.2.1 t.2.2

/-- The span of the canonical family after killing the original vertical variables. -/
def basisOriginSpan (l : ℕ) : Submodule R (ZeroVerticalQuotient R l) :=
  Submodule.span R (Set.range fun t : BasisIndex l ↦ zeroVerticalQuotientMap R (basisPolynomial R t.1 t.2.1 t.2.2))

local notation "V" => basisOriginSpan R l

private theorem secondAxisAmbientSpan_maps_to_basisOriginSpan {p : P}
    (hp : p ∈ secondAxisAmbientSpan R l) : φ p ∈ V := by
  have hLe : secondAxisAmbientSpan R l ≤ (V).comap (φ).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f, e⟩, rfl⟩
    change φ (secondAxisPolynomial R f e) ∈ V
    apply Submodule.subset_span
    exact ⟨⟨f, 0, e⟩, by simp⟩
  exact hLe hp

private theorem x_mul_exchange_secondAxisSpan_maps_to_basisOriginSpan {p : P}
    (hp : p ∈ secondAxisAmbientSpan R l) : φ x₁ * φ (exchangeCoordinates R p) ∈ V := by
  let F : P →ₗ[R] S :=
    (LinearMap.mulLeft R (φ x₁)).comp ((φ).toLinearMap.comp (exchangeCoordinates R).toLinearMap)
  have hLe : secondAxisAmbientSpan R l ≤ (V).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f, e⟩, rfl⟩
    change φ x₁ * φ (exchangeCoordinates R (secondAxisPolynomial R f e)) ∈ V
    apply Submodule.subset_span
    refine ⟨⟨exchangeAssignment f, e + 1, 0⟩, ?_⟩
    change φ (basisPolynomial R (exchangeAssignment f) (e + 1) 0) = _
    rw [basisPolynomial_zero_right R _ (Nat.succ_pos e), Nat.succ_sub_one,
      exchangeAssignment_apply_apply, basisPolynomial_zero_left, map_mul]
  exact hLe hp

private theorem common_factor_preserves_basisOriginSpan {p : S} (hp : p ∈ V) :
    φ x₁ * φ x₂ * p ∈ V := by
  let F : S →ₗ[R] S := LinearMap.mulLeft R (φ x₁ * φ x₂)
  have hLe : V ≤ (V).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f, e₁, e₂⟩, rfl⟩
    change φ x₁ * φ x₂ * φ (basisPolynomial R f e₁ e₂) ∈ V
    apply Submodule.subset_span
    refine ⟨⟨f, e₁ + 1, e₂ + 1⟩, ?_⟩
    change φ (basisPolynomial R f (e₁ + 1) (e₂ + 1)) = _
    rw [basisPolynomial_succ_succ, map_mul, map_mul]
  exact hLe hp

private theorem homogeneous_maps_to_basisOriginSpan (d : ℕ) (p : P)
    (hp : p.IsWeightedHomogeneous ω d) : φ p ∈ V := by
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    obtain ⟨q, hq, t, ht, ht₀, he⟩ := exists_secondAxisHomogeneousLift R p d hp
    rw [he]
    apply Submodule.add_mem _ (secondAxisAmbientSpan_maps_to_basisOriginSpan R hq)
    by_cases hd : d = 0
    · rw [ht₀ hd, map_zero, mul_zero]
      exact Submodule.zero_mem _
    · obtain ⟨q', hq', t', ht', _, hEq⟩ := exists_secondAxisHomogeneousLift R (exchangeCoordinates R t) (d - 1)
        (exchangeCoordinates_horizontalDegree R _ ht)
      have hSwap := congrArg (exchangeZeroVertical R) hEq
      simp only [map_add, map_mul, exchangeZeroVertical_mk, exchangeCoordinates_apply_apply,
        exchangeCoordinates_x, exchangeLabel_zero] at hSwap
      rw [hSwap, mul_add, ← mul_assoc (φ x₁) (φ x₂)]
      apply Submodule.add_mem _ (x_mul_exchange_secondAxisSpan_maps_to_basisOriginSpan R hq')
      apply common_factor_preserves_basisOriginSpan R
      exact ih (d - 1 - 1) (by omega) (exchangeCoordinates R t') (exchangeCoordinates_horizontalDegree R _ ht')

/-- Every polynomial restricts to the span of the canonical family at the vertical origin. -/
theorem basisOriginSpan_eq_top : V = ⊤ := by
  classical
  apply top_unique
  intro a _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change φ p ∈ V
  let s := weightedHomogeneousComponent_finsupp (w := ω) p
  rw [← sum_weightedHomogeneousComponent ω p, finsum_eq_sum _ s, map_sum]
  exact Submodule.sum_mem _ fun d _ ↦ homogeneous_maps_to_basisOriginSpan R d (H d p)
    (weightedHomogeneousComponent_mem ω p d)

end QtSelection.Geometry.Polygraph.RankTwo
