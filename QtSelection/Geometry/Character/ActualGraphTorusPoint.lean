import QtSelection.Geometry.Replication.GraphTangentTorus
import QtSelection.Geometry.Replication.ActualTangentSubmodule

/-!
# Torus-fixed points of the actual graph closure

The coordinate-change torus fixes the monomial triple and its given lift
to the scheme-theoretic graph closure.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TrivSqZeroExt

universe u

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent

variable (K : Type u) [Field K] {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm hsum)
local notation "X" => globalUnionGraphClosure K hn hm hsum
local notation "Y" => unionGraphAmbient K hn hm hsum

/-- Diagonal scale on the ambient product fixes the genuine monomial triple. -/
theorem globalGraphMonomialPoint_torus_fixed (a b : Kˣ) :
    globalGraphMonomialPoint K D hn hm h ≫
      coordinateChangeUnionAmbient hn hm (namedScalePlaneEquiv K a b) =
    globalGraphMonomialPoint K D hn hm h := by
  let z : DiagramTangentFamily K D := 0
  let red := Spec.map (CommRingCat.ofHom (fstHom K K K).toRingHom)
  calc
    _ = (red ≫ globalGraphTangentFamilyPoint K D hn hm h z) ≫
        coordinateChangeUnionAmbient hn hm (namedScalePlaneEquiv K a b) := by
      rw [globalGraphTangentFamilyPoint_specialFiber]
    _ = red ≫ globalGraphTangentFamilyPoint K D hn hm h (scaleTangentFamily K D a b z) := by
      rw [Category.assoc, globalGraphTangentFamilyPoint_torus]
    _ = _ := globalGraphTangentFamilyPoint_specialFiber K D hn hm h _

/-- The lift of the monomial triple to the graph closure is fixed by scale. -/
theorem actualGraphMonomialLift_torus_fixed
    (z : Spec (CommRingCat.of K) ⟶ X)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) (a b : Kˣ) :
    z ≫ coordinateChangeUnionClosure hn hm (namedScalePlaneEquiv K a b) = z := by
  apply (cancel_mono (j)).mp
  rw [Category.assoc, coordinateChangeUnionClosure_imageι, ← Category.assoc,
    hz, globalGraphMonomialPoint_torus_fixed]

variable {K}

/-- The ambient coordinate change acts by a scheme isomorphism with the
inverse coordinate change as inverse. -/
def coordinateChangeUnionAmbientIso (e : PlaneCoordinateAutomorphism K) : Y ≅ Y where
  hom := coordinateChangeUnionAmbient hn hm e
  inv := coordinateChangeUnionAmbient hn hm e.symm
  hom_inv_id := by rw [coordinateChangeUnionAmbient_trans, AlgEquiv.self_trans_symm,
    coordinateChangeUnionAmbient_refl]
  inv_hom_id := by rw [coordinateChangeUnionAmbient_trans, AlgEquiv.symm_trans_self,
    coordinateChangeUnionAmbient_refl]

end QtSelection.Geometry.Replication
