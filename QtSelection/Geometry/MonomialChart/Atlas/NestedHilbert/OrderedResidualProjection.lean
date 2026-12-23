import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualProjection
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SchemeForward

/-!
# The ordered nested Hilbert residual incidence

This model retains the complete ordering on the containing Hilbert point
and identifies its last label with the residual point. The fibre before
reduction is the fibre of the ordinary residual projection over that pair.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open MvPolynomial

universe u

variable (S : Type u) [CommRing S] (n : ℕ)

local notation "Plane" => Spec (CommRingCat.of (MvPolynomial PlaneVar S))
local notation "planeBase" => Spec.algebraMap S (MvPolynomial PlaneVar S)

/-- Project the ordered tuple onto its last label. -/
def orderedLastPointMap : orderedPointSpace S (n + 1) ⟶ Plane :=
  Spec.map (CommRingCat.ofHom (rename (R := S)
    (fun v : PlaneVar ↦ ((⟨Fin.last n⟩, match v with | .x => false | .y => true) :
      OrderedLabel.{u} (n + 1) × Bool))).toRingHom)

@[reassoc]
theorem orderedLastPointMap_overBase : orderedLastPointMap S n ≫ planeBase = orderedPointToBase S (n + 1) := by
  unfold orderedLastPointMap orderedPointToBase Spec.algebraMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : S →+* OrderedCoordinateRing S (n + 1) ↦ Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro a
  simp [MvPolynomial.algebraMap_eq]

variable [Algebra ℚ S]

local notation "X" => isospectralHilbertScheme S (Nat.succ_pos n)
local notation "H" => nestedHilbertPlaneResidualAmbient S n
local notation "α" => nestedHilbertToPlaneResidualAmbient S n

/-- The bigger ordered ideal together with its distinguished last label. -/
def isospectralToResidualAmbient : X ⟶ H :=
  pullback.lift (isospectralToHilbert S (Nat.succ_pos n))
    (isospectralToOrderedPoints S (Nat.succ_pos n) ≫ orderedLastPointMap S n) (by
      rw [Category.assoc (isospectralToOrderedPoints S _), orderedLastPointMap_overBase, isospectralToOrderedPoints_comp_toBase])

@[reassoc (attr := simp)]
theorem isospectralToResidualAmbient_fst :
    isospectralToResidualAmbient S n ≫ pullback.fst _ _ = isospectralToHilbert S (Nat.succ_pos n) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem isospectralToResidualAmbient_snd : isospectralToResidualAmbient S n ≫ pullback.snd _ _ =
    isospectralToOrderedPoints S (Nat.succ_pos n) ≫ orderedLastPointMap S n :=
  pullback.lift_snd _ _ _

/-- The full ordered residual incidence before reduction. -/
abbrev orderedNestedResidualRaw : Scheme.{u} := pullback (isospectralToResidualAmbient S n) (α)

/-- The reduced ordered nested scheme in the last-label presentation. -/
abbrev orderedNestedResidualScheme : Scheme.{u} := schemeReduction (orderedNestedResidualRaw S n)

/-- The projection forgetting the choice of nested smaller ideal. -/
abbrev orderedNestedResidualProjection : orderedNestedResidualScheme S n ⟶ X :=
  schemeReductionι _ ≫ pullback.fst (isospectralToResidualAmbient S n) (α)

instance orderedNestedResidualProjection_isProper : IsProper (orderedNestedResidualProjection S n) :=
  inferInstanceAs (IsProper (schemeReductionι (orderedNestedResidualRaw S n) ≫
    pullback.fst (isospectralToResidualAmbient S n) (α)))

/-- The raw fibre is the base change of the ordinary residual projection
along the ordered ideal and its last label. -/
def orderedNestedResidualRawFiberIso {W : Scheme.{u}} (x : W ⟶ X) :
    pullback x (pullback.fst (isospectralToResidualAmbient S n) (α)) ≅
      pullback (x ≫ isospectralToResidualAmbient S n) (α) :=
  pullbackRightPullbackFstIso (isospectralToResidualAmbient S n) (α) x

/-- The reduction comparison on each ordered residual fibre. -/
def orderedNestedResidualFiberComparison {W : Scheme.{u}} (x : W ⟶ X) : pullback x (orderedNestedResidualProjection S n) ⟶
    pullback (x ≫ isospectralToResidualAmbient S n) (α) :=
  (pullbackLeftPullbackSndIso x (pullback.fst (isospectralToResidualAmbient S n) (α))
      (schemeReductionι (orderedNestedResidualRaw S n))).inv ≫ pullback.fst _ _ ≫
    (orderedNestedResidualRawFiberIso S n x).hom

instance {W : Scheme.{u}} (x : W ⟶ X) : IsClosedImmersion (orderedNestedResidualFiberComparison S n x) := by
  unfold orderedNestedResidualFiberComparison
  infer_instance

instance {W : Scheme.{u}} (x : W ⟶ X) : Surjective (orderedNestedResidualFiberComparison S n x) := by
  unfold orderedNestedResidualFiberComparison
  infer_instance

/-- If the ordinary residual fibre is reduced, reduction of the total
ordered residual incidence has no effect on this fibre. -/
def orderedNestedResidualFiberIso {W : Scheme.{u}} (x : W ⟶ X)
    [IsReduced (pullback (x ≫ isospectralToResidualAmbient S n) (α))] :
    pullback x (orderedNestedResidualProjection S n) ≅ pullback (x ≫ isospectralToResidualAmbient S n) (α) := by
  let : IsIso (orderedNestedResidualFiberComparison S n x) :=
    isIso_of_isClosedImmersion_of_surjective _
  exact asIso (orderedNestedResidualFiberComparison S n x)

end QtSelection.Geometry.MonomialChart.Atlas
