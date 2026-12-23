import QtSelection.Geometry.Replication.FamilyTangent
import QtSelection.Geometry.Replication.NamedPlane

/-!
# Horizontal pullback of a tangent family in the Ferrers coordinates

The named tangent family is the same embedded deformation over the dual
numbers after renaming the plane variables. Its special fiber is the named
monomial family, and its pullback is the deformation of the stretched
diagram with tangent map in the residue-zero summand.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MonomialTangent RowPolynomials TrivSqZeroExt
open QuadraticChart (PlaneVar)
open scoped QtSelection.Geometry

variable (k : Type*) [CommRing k] (μ : YoungDiagram)

local notation "A" => Plane k
local notation "I" => diagramIdeal k μ
local notation "T" => I →ₗ[A] (A ⧸ I)

/-- The embedded dual-number deformation in the named Ferrers coordinates. -/
def namedTangentAffineFamily (φ : T) : AffineFamily PlaneVar (DualNumber k) μ.card :=
  toNamedPlaneFamily (tangentAffineFamily k μ φ)

@[simp] theorem namedTangentAffineFamily_ideal (φ : T) :
    (namedTangentAffineFamily k μ φ).ideal =
      (tangentAffineFamily k μ φ).ideal.map (namedPlaneEquiv (DualNumber k)).toRingHom :=
  rfl

/-- The deformation specializes to the named monomial diagram family. -/
theorem namedTangentAffineFamily_specialFiber (φ : T) :
    (namedTangentAffineFamily k μ φ).baseChange (fstHom k k k).toRingHom =
      namedDiagramAffineFamily k μ := by
  rw [namedTangentAffineFamily, toNamedPlaneFamily_baseChange, tangentAffineFamily_specialFiber]
  rfl

private theorem cast_toNamedPlaneFamily {a b : ℕ} (e : a = b)
    (F : AffineFamily (Fin 2) (DualNumber k) a) :
    (e ▸ toNamedPlaneFamily F : AffineFamily PlaneVar (DualNumber k) b) =
      toNamedPlaneFamily (e ▸ F : AffineFamily (Fin 2) (DualNumber k) b) := by
  cases e
  rfl

/-- Horizontal pullback sends the named tangent family to the one determined
by the residue-zero tangent pullback on the stretched diagram. -/
theorem namedHorizontalPullback_tangentAffineFamily [IsDomain k] {N : ℕ} (hN : 0 < N) (φ : T) :
    ((card_stretch N μ).symm ▸ namedHorizontalPullback hN (namedTangentAffineFamily k μ φ) :
        AffineFamily PlaneVar (DualNumber k) (stretch N μ).card) =
      namedTangentAffineFamily k (stretch N μ) (tangentPullback k μ hN φ) := by
  rw [namedTangentAffineFamily, namedHorizontalPullback_toNamedPlaneFamily, cast_toNamedPlaneFamily,
    horizontalPullback_tangentAffineFamily]
  rfl

end QtSelection.Geometry.Replication
