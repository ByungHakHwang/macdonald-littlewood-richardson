import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedFrameTransition
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedTangent

/-!
# Coefficient change of the adapted overlap maps
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart MonomialChart.Representable
open QuadraticChart (Plane)

variable {R T ι κ : Type*} [CommRing R] [CommRing T] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {e : Option ι → ℕ × ℕ} {d : Option κ → ℕ × ℕ}
  (P : AdaptedNestedPoint R e) (Q : AdaptedNestedPoint R d)

local notation "bigIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint P))

/-- Evaluating a polynomial class in adapted coordinates commutes with
change of coefficients. -/
theorem adaptedLargeCoordinateEquiv_map_mk (f : R →+* T) (p : Plane (R := R)) :
    adaptedLargeCoordinateEquiv (P.map f)
        (Ideal.Quotient.mk bigIdeal[P.map f] (MvPolynomial.map f p)) =
      f ∘ adaptedLargeCoordinateEquiv P (Ideal.Quotient.mk bigIdeal[P] p) := by
  change (↑(shearFrame (P.map f).lastCoordinate)⁻¹ : Matrix (Option ι) (Option ι) T) *ᵥ
      ((P.map f).largerPoint.toOperators.quotientEquiv
        (Ideal.Quotient.mk bigIdeal[P.map f] (MvPolynomial.map f p))) =
    f ∘ ((↑(shearFrame P.lastCoordinate)⁻¹ : Matrix (Option ι) (Option ι) R) *ᵥ
      (P.largerPoint.toOperators.quotientEquiv (Ideal.Quotient.mk bigIdeal[P] p)))
  simp only [Operators.quotientEquiv_mk, AdaptedNestedPoint.map_largerPoint,
    MatrixPoint.map_orbit, AdaptedNestedPoint.lastCoordinate_map, shearFrame_inv_mulVec]
  funext i
  cases i with
  | none => simp [padTop]
  | some i => simp [padTop, Function.comp_apply]

/-- The change of larger adapted frame commutes with coefficient change. -/
theorem adaptedFrameTransition_map (f : R →+* T)
    (h : bigIdeal[P] = bigIdeal[Q]) (h' : bigIdeal[P.map f] = bigIdeal[Q.map f])
    (z : Option ι → R) :
    adaptedFrameTransition (P.map f) (Q.map f) h' (f ∘ z) =
      f ∘ adaptedFrameTransition P Q h z := by
  obtain ⟨z, rfl⟩ := (adaptedLargeCoordinateEquiv P).surjective z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← adaptedLargeCoordinateEquiv_map_mk P f p, adaptedFrameTransition_mk,
    adaptedLargeCoordinateEquiv_map_mk Q f p, adaptedFrameTransition_mk]

/-- The reduction of a transition between two lifted frames is the
transition between the corresponding special-fiber frames. -/
theorem adaptedFrameTransition_dualLifts_reduce
    (p : AdaptedDualLifts P) (q : AdaptedDualLifts Q)
    (h : bigIdeal[P] = bigIdeal[Q]) (h' : bigIdeal[Subtype.val p] = bigIdeal[Subtype.val q])
    (z : Option ι → DualNumber R) :
    TrivSqZeroExt.fst ∘ adaptedFrameTransition p.val q.val h' z =
      adaptedFrameTransition P Q h (TrivSqZeroExt.fst ∘ z) := by
  rcases p with ⟨p, rfl⟩
  rcases q with ⟨q, rfl⟩
  exact (adaptedFrameTransition_map p q (TrivSqZeroExt.fstHom R R R).toRingHom h' h z).symm

end QtSelection.Geometry.NestedCommutator
