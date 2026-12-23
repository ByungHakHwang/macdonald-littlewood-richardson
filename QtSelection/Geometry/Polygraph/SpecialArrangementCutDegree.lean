import QtSelection.Geometry.Polygraph.GradedProduct
import QtSelection.Geometry.Polygraph.HorizontalDegreeModule
import QtSelection.Geometry.Polygraph.SpecialArrangementCutEquiv

/-!
# Homogeneous lifts into a special cut of the actual polygraph
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*)

local notation "A" => CoordinateRing K ι (Unit ⊕ κ)
local notation "D" => CoordinateRing K ι κ
local notation "inc" => addedRelabelHom K ι (Sum.inr : κ → Unit ⊕ κ)
local notation "y" => additionalCoordinate K ι (Unit ⊕ κ) (Sum.inl (), true)
local notation "w" => horizontalDegreeWeight

private theorem addedInr_horizontalProjection (d : ℕ) (a : D) :
    coordinateRingHomogeneousComponent K ι (Unit ⊕ κ) w d (inc a) =
      inc (coordinateRingHomogeneousComponent K ι κ w d a) := by
  apply toSections_injective K ι (Unit ⊕ κ)
  funext f
  change restrict K ι (Unit ⊕ κ) f (coordinateRingHomogeneousComponent K ι (Unit ⊕ κ) w d (inc a)) =
    restrict K ι (Unit ⊕ κ) f (inc (coordinateRingHomogeneousComponent K ι κ w d a))
  rw [restrict_coordinateRingHomogeneousComponent, restrict_addedRelabelHom,
    restrict_addedRelabelHom, restrict_coordinateRingHomogeneousComponent]

private theorem distinguishedVerticalPower_horizontalComponent (n : ℕ) :
    coordinateRingHomogeneousComponent K ι (Unit ⊕ κ) w 0 ((y : A) ^ n) = y ^ n := by
  apply toSections_injective K ι (Unit ⊕ κ)
  funext f
  change restrict K ι (Unit ⊕ κ) f (coordinateRingHomogeneousComponent K ι (Unit ⊕ κ) w 0 (y ^ n)) =
    restrict K ι (Unit ⊕ κ) f (y ^ n)
  rw [restrict_coordinateRingHomogeneousComponent, map_pow, restrict_additionalCoordinate]
  have h : (X (f (.inl ()), true) ^ n : OrderedRing K ι).IsWeightedHomogeneous
      (orderedAxisWeight ι w) 0 := by
    simpa [orderedAxisWeight, horizontalDegreeWeight] using
      (isWeightedHomogeneous_X K (orderedAxisWeight ι w) (f (.inl ()), true)).pow n
  rw [weightedHomogeneousComponent_of_mem h, ite_eq_left rfl]

/-- The polynomial lift preserves horizontal degree when every coefficient
belongs to the same horizontal degree. -/
theorem specialArrangementLift_mem_horizontalDegreeModule (d : ℕ) (p : Polynomial D)
    (hp : ∀ n, p.coeff n ∈ horizontalDegreeModule K ι κ d) :
    specialArrangementLift K ι κ p ∈ horizontalDegreeModule K ι (Unit ⊕ κ) d := by
  classical
  rw [← p.sum_monomial_eq, Polynomial.sum, map_sum]
  apply Submodule.sum_mem
  intro n _
  have hMon : specialArrangementLift K ι κ (Polynomial.monomial n (p.coeff n)) =
      inc (p.coeff n) * y ^ n := Polynomial.eval₂_monomial _ _
  rw [hMon, mem_horizontalDegreeModule]
  change coordinateRingHomogeneousComponent K ι (Unit ⊕ κ) w d (inc (p.coeff n) * y ^ n) = _
  rw [coordinateRingComponent_mul_homogeneous K ι (Unit ⊕ κ) w d 0 _ _
    (distinguishedVerticalPower_horizontalComponent K ι κ n), ite_eq_right (Nat.not_lt_zero d), Nat.sub_zero,
    addedInr_horizontalProjection K ι κ d]
  exact congrArg (fun a : D ↦ inc a * y ^ n) ((mem_horizontalDegreeModule K ι κ d (p.coeff n)).mp (hp n))

end QtSelection.Geometry.Polygraph
