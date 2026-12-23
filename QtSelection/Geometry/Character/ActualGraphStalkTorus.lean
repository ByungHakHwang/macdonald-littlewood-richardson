import QtSelection.Geometry.Character.ActualGraphTorusPoint
import QtSelection.Geometry.FixedPointStalkIso

/-!
# The actual torus action on the graph and ambient local rings
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas


variable (K : Type u) [Field K] {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm hsum)
local notation "X" => globalUnionGraphClosure K hn hm hsum
local notation "Y" => unionGraphAmbient K hn hm hsum

local notation "cp" => IsLocalRing.closedPoint K

private theorem fixedOnPoints {U V : Scheme.{u}} (f : U ⟶ V) (g : V ⟶ V)
    (hf : f ≫ g = f) (s : U) : g (f s) = f s :=
  congrArg (fun t : U ⟶ V ↦ t s) hf

private def closureScaleIso (a b : Kˣ) : X ≅ X :=
  coordinateChangeUnionClosureIso hn hm (namedScalePlaneEquiv K a b)

private theorem ambientSchemeFix (z : Spec (CommRingCat.of K) ⟶ X) (a b : Kˣ)
    (hf : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    (z ≫ j) ≫ (coordinateChangeUnionAmbientIso hn hm (namedScalePlaneEquiv K a b)).hom =
      z ≫ j :=
  (congrArg (· ≫ (coordinateChangeUnionAmbientIso hn hm (namedScalePlaneEquiv K a b)).hom) hf).trans
    ((globalGraphMonomialPoint_torus_fixed K D hn hm h a b).trans hf.symm)


/-- Torus pullback on the ambient Hilbert product stalk at the monomial point. -/
def actualAmbientStalkTorusIso
    (z : Spec (CommRingCat.of K) ⟶ X) (a b : Kˣ)
    (_hf : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    (Y).presheaf.stalk (j (z cp)) ≅ (Y).presheaf.stalk (j (z cp)) :=
  fixedPointStalkIso (coordinateChangeUnionAmbientIso hn hm (namedScalePlaneEquiv K a b)) (j (z cp))
    (fixedOnPoints (z ≫ j) _ (ambientSchemeFix K D hn hm h z a b _hf) cp)

/-- Torus pullback on the graph stalk at the monomial point. -/
def actualGraphStalkTorusIso
    (z : Spec (CommRingCat.of K) ⟶ X) (a b : Kˣ)
    (_hf : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    (X).presheaf.stalk (z cp) ≅ (X).presheaf.stalk (z cp) :=
  fixedPointStalkIso (closureScaleIso K hn hm a b) (z cp)
    (fixedOnPoints z _ (actualGraphMonomialLift_torus_fixed K D hn hm h z _hf a b) cp)

/-- The ambient stalk action as an equivalence of rings. -/
abbrev actualAmbientStalkTorus (z : Spec (CommRingCat.of K) ⟶ X) (a b : Kˣ)
    (_hf : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    (Y).presheaf.stalk (j (z cp)) ≃+* (Y).presheaf.stalk (j (z cp)) :=
  (actualAmbientStalkTorusIso K D hn hm h z a b _hf).commRingCatIsoToRingEquiv

/-- The original stalk quotient map commutes with the two geometric actions. -/
theorem actualGraphStalkTorus_commutes
    (z : Spec (CommRingCat.of K) ⟶ X) (a b : Kˣ)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    (actualAmbientStalkTorusIso K D hn hm h z a b hz).hom ≫ (j).stalkMap (z cp) =
      (j).stalkMap (z cp) ≫ (actualGraphStalkTorusIso K D hn hm h z a b hz).hom := by
  let eX := closureScaleIso K hn hm a b
  let eY := coordinateChangeUnionAmbientIso hn hm (namedScalePlaneEquiv K a b)
  have hEq : (j) ≫ eY.hom = eX.hom ≫ (j) :=
    (coordinateChangeUnionClosure_imageι hn hm (namedScalePlaneEquiv K a b)).symm
  unfold actualAmbientStalkTorusIso actualGraphStalkTorusIso
  exact fixedPointStalkIso_naturality (j) eX eY hEq (z cp)
    (fixedOnPoints z eX.hom (actualGraphMonomialLift_torus_fixed K D hn hm h z hz a b) cp)
    (fixedOnPoints (z ≫ j) eY.hom (ambientSchemeFix K D hn hm h z a b hz) cp)

/-- The evaluation through the actual monomial rational point is invariant. -/
theorem actualAmbientStalkTorus_point
    (z : Spec (CommRingCat.of K) ⟶ X) (a b : Kˣ)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    (actualAmbientStalkTorusIso K D hn hm h z a b hz).hom ≫ Scheme.stalkClosedPointTo (z ≫ j) =
      Scheme.stalkClosedPointTo (z ≫ j) := by
  unfold actualAmbientStalkTorusIso
  exact fixedPointStalkIso_comp_stalkClosedPointTo
    (coordinateChangeUnionAmbientIso hn hm (namedScalePlaneEquiv K a b)) (z ≫ j)
    (ambientSchemeFix K D hn hm h z a b hz)
    (fixedOnPoints (z ≫ j) _ (ambientSchemeFix K D hn hm h z a b hz) cp)

end QtSelection.Geometry.Replication
