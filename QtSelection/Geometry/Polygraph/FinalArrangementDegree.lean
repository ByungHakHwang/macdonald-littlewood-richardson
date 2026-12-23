import QtSelection.Geometry.Polygraph.FinalArrangementPrincipal
import QtSelection.Geometry.Polygraph.HomogeneousComponents
import QtSelection.Geometry.Polygraph.OriginalTypeRelabel

/-!
# Degree shift for the last arrangement cut
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] {ι : Type*} (κ : Type*)

local notation "A" => CoordinateRing R ι κ
local notation "q" => Ideal.Quotient.mk (relations R ι κ)

/-- Multiplication by an original horizontal variable shifts the actual
polygraph component by the weight of that variable. -/
theorem coordinateRingHomogeneousComponent_mul_originalHorizontalCoordinate
    (w : Bool → ℕ) (d : ℕ) (i : ι) (a : A) :
    coordinateRingHomogeneousComponent R ι κ w (d + w false)
      (a * originalHorizontalCoordinate R ι κ i) =
      coordinateRingHomogeneousComponent R ι κ w d a * originalHorizontalCoordinate R ι κ i := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  let z : (ι × Bool) ⊕ (κ × Bool) := .inl (i, false)
  have hx : originalHorizontalCoordinate R ι κ i = q (X z) := by
    simp [originalHorizontalCoordinate, originalCoordinates, z]
  rw [hx, mul_comm (q p), ← map_mul, coordinateRingHomogeneousComponent_mk,
    coordinateRingHomogeneousComponent_mk, mul_comm _ (q (X z)), ← map_mul]
  exact congrArg q (weightedHomogeneousComponent_mul_X (ambientAxisWeight ι κ w) d z p)

/-- The principal cut has no components of degree below the degree of its
generating coordinate. -/
theorem coordinateRingHomogeneousComponent_mul_originalHorizontalCoordinate_eq_zero
    (w : Bool → ℕ) (d : ℕ) (i : ι) (a : A) (hd : d < w false) :
    coordinateRingHomogeneousComponent R ι κ w d (a * originalHorizontalCoordinate R ι κ i) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  let z : (ι × Bool) ⊕ (κ × Bool) := .inl (i, false)
  have hx : originalHorizontalCoordinate R ι κ i = q (X z) := by
    simp [originalHorizontalCoordinate, originalCoordinates, z]
  rw [hx, mul_comm (q p), ← map_mul, coordinateRingHomogeneousComponent_mk,
    weightedHomogeneousComponent_mul_X_eq_zero (ambientAxisWeight ι κ w) d z hd, map_zero]

/-- Original-label permutations preserve each weighted degree. -/
theorem coordinateRingHomogeneousComponent_originalRelabelEquiv {ι' : Type*}
    (e : ι ≃ ι') (w : Bool → ℕ) (d : ℕ) (a : A) :
    coordinateRingHomogeneousComponent R ι' κ w d (originalRelabelEquiv R κ e a) =
      originalRelabelEquiv R κ e (coordinateRingHomogeneousComponent R ι κ w d a) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  let f := (e.prodCongr (Equiv.refl Bool)).sumCongr (Equiv.refl (κ × Bool))
  rw [originalRelabelEquiv_mk, coordinateRingHomogeneousComponent_mk,
    coordinateRingHomogeneousComponent_mk, originalRelabelEquiv_mk]
  apply congrArg (Ideal.Quotient.mk (relations R ι' κ))
  change weightedHomogeneousComponent (ambientAxisWeight ι' κ w) d (rename f p) =
    rename f (weightedHomogeneousComponent (ambientAxisWeight ι κ w) d p)
  have hf : ambientAxisWeight ι' κ w ∘ f = ambientAxisWeight ι κ w := by
    funext z
    cases z <;> rfl
  rw [weightedHomogeneousComponent_rename, hf]

variable [IsDomain R]

/-- Multiplication by the cut coordinate is an exact shift on homogeneous
elements, with the converse following from regularity of the coordinate. -/
theorem isHomogeneous_mul_originalHorizontalCoordinate_iff (w : Bool → ℕ)
    (d : ℕ) (i : ι) (a : A) :
    coordinateRingHomogeneousComponent R ι κ w (d + w false)
      (a * originalHorizontalCoordinate R ι κ i) = a * originalHorizontalCoordinate R ι κ i ↔
      coordinateRingHomogeneousComponent R ι κ w d a = a := by
  rw [coordinateRingHomogeneousComponent_mul_originalHorizontalCoordinate]
  exact (mul_originalHorizontalCoordinate_injective R ι κ i).eq_iff

end QtSelection.Geometry.Polygraph
