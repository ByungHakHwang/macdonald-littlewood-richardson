import QtSelection.Geometry.Polygraph.CoordinateAxes
import QtSelection.Geometry.Polygraph.GradedMap

/-!
# Section evaluation with coefficients in the vertical fraction field
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*)

local notation "V" => VerticalRing K ι
local notation "F" => FractionRing V
local notation "P" => MvPolynomial ι F
local notation "A" => CoordinateRing K ι κ

/-- Vertical coefficients act as scalar coefficients of horizontal polynomials. -/
@[instance_reducible]
def horizontalPolynomialVerticalAlgebra : Algebra V P :=
  Algebra.compHom P (algebraMap V F)

attribute [local instance] horizontalPolynomialVerticalAlgebra

/-- Separate out the horizontal variables and extend the vertical coefficients to their fraction field. -/
def orderedAsHorizontalPolynomial : OrderedRing K ι →+* P :=
  (MvPolynomial.map (algebraMap V F)).comp (orderedCoordinateAxesEquiv K ι).toRingEquiv.toRingHom

@[simp]
theorem orderedAsHorizontalPolynomial_horizontal (i : ι) :
    orderedAsHorizontalPolynomial K ι (X (i, false)) = X i := by
  change MvPolynomial.map (algebraMap V F) (orderedCoordinateAxesEquiv K ι (X (i, false))) = _
  rw [orderedCoordinateAxesEquiv_horizontal, map_X]

@[simp]
theorem orderedAsHorizontalPolynomial_vertical (i : ι) :
    orderedAsHorizontalPolynomial K ι (X (i, true)) = C (algebraMap V F (X i)) := by
  change MvPolynomial.map (algebraMap V F) (orderedCoordinateAxesEquiv K ι (X (i, true))) = _
  rw [orderedCoordinateAxesEquiv_vertical, map_C]

/-- Functions on polygraph sections, with coefficients in the vertical fraction field. -/
def evalHorizontalSections : A →ₐ[V] ((κ → ι) → P) :=
  AlgHom.pi fun f ↦
    { ((orderedAsHorizontalPolynomial K ι).comp (restrict K ι κ f).toRingHom) with
      commutes' := by
        intro v
        change orderedAsHorizontalPolynomial K ι
          (restrict K ι κ f (originalCoordinates K ι κ (rename (fun i : ι ↦ (i, true)) v))) =
            C (algebraMap V F v)
        rw [show restrict K ι κ f (originalCoordinates K ι κ (rename (fun i : ι ↦ (i, true)) v)) =
          rename (fun i : ι ↦ (i, true)) v from
            DFunLike.congr_fun (restrict_originalCoordinates K ι κ f) _]
        change MvPolynomial.map (algebraMap V F) (orderedCoordinateAxesEquiv K ι
          (rename (fun i : ι ↦ (i, true)) v)) = _
        rw [orderedCoordinateAxesEquiv_rename_vertical, map_C] }

@[simp]
theorem evalHorizontalSections_apply (a : A) (f : κ → ι) :
    evalHorizontalSections K ι κ a f = orderedAsHorizontalPolynomial K ι (restrict K ι κ f a) := rfl

theorem evalHorizontalSections_injective : Function.Injective (evalHorizontalSections K ι κ) := by
  intro a b hab
  apply toSections_injective K ι κ
  funext f
  exact (orderedCoordinateAxesEquiv K ι).injective
    ((MvPolynomial.map_injective (algebraMap V F) (IsFractionRing.injective V F)) (congrFun hab f))

/-- Horizontal coordinates have weight one and vertical coefficients weight zero. -/
def horizontalDegreeWeight (b : Bool) : ℕ := if b then 0 else 1

/-- Projection to the horizontal component of the given degree. -/
abbrev horizontalComponent (d : ℕ) : A →ₗ[K] A :=
  coordinateRingHomogeneousComponent K ι κ horizontalDegreeWeight d

private theorem orderedAsHorizontalPolynomial_component (d : ℕ) (p : OrderedRing K ι) :
    orderedAsHorizontalPolynomial K ι
        (weightedHomogeneousComponent (orderedAxisWeight ι horizontalDegreeWeight) d p) =
      homogeneousComponent d (orderedAsHorizontalPolynomial K ι p) := by
  change _ = weightedHomogeneousComponent (fun _ : ι ↦ (1 : ℕ)) d _
  symm
  refine weightedHomogeneousComponent_ringHom _ _ (orderedAsHorizontalPolynomial K ι) ?_ ?_ _ _
  · intro a
    have h : orderedCoordinateAxesEquiv K ι (C a) = C (C a) :=
      (orderedCoordinateAxesEquiv K ι).commutes a
    change (MvPolynomial.map (algebraMap V F) (orderedCoordinateAxesEquiv K ι (C a))).IsWeightedHomogeneous _ _
    rw [h, map_C]
    exact isWeightedHomogeneous_C _ _
  · rintro ⟨i, b⟩
    cases b
    · rw [orderedAsHorizontalPolynomial_horizontal]
      exact isWeightedHomogeneous_X F _ i
    · rw [orderedAsHorizontalPolynomial_vertical]
      exact isWeightedHomogeneous_C _ _

theorem evalHorizontalSections_component (d : ℕ) (a : A) (f : κ → ι) :
    evalHorizontalSections K ι κ (horizontalComponent K ι κ d a) f =
      homogeneousComponent d (evalHorizontalSections K ι κ a f) := by
  rw [evalHorizontalSections_apply, restrict_coordinateRingHomogeneousComponent,
    orderedAsHorizontalPolynomial_component, evalHorizontalSections_apply]

end QtSelection.Geometry.Polygraph
