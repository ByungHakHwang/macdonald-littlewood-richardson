import QtSelection.Geometry.Character.TripleChartTorus
import QtSelection.Geometry.Character.ActualGraphStalkAlgebra

/-!
# The chart scaling parameters for an ambient point action
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Replication

set_option maxSynthPendingDepth 4

variable (K : Type u) [Field K] {n m : ℕ}
  (L : FerrersIndex.{u} n) (M : FerrersIndex.{u} m) (N : FerrersIndex.{u} (n + m))
  (hn : 0 < n) (hm : 0 < m)

/-- The chart ring automorphism inducing the specified ambient point
action uses the inverse of each geometric scaling parameter. -/
theorem chartTripleInclusion_torus_inverse_parameters (a b : Kˣ) :
    Spec.map (CommRingCat.ofHom (tripleChartScale K L M N a⁻¹ b⁻¹).toRingHom) ≫
      chartTripleInclusion K L M N hn hm (Nat.add_pos_left hn m) =
    chartTripleInclusion K L M N hn hm (Nat.add_pos_left hn m) ≫
      coordinateChangeUnionAmbient hn hm (namedScalePlaneEquiv K a b) := by
  rw [chartTripleInclusion_torus, namedScalePlaneEquiv_symm, inv_inv, inv_inv]

local notation "hsum" => Nat.add_pos_left hn m
local notation "Y" => unionGraphAmbient K hn hm hsum
local notation "X" => globalUnionGraphClosure K hn hm hsum
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm hsum)
local notation "c" => chartTripleInclusion K L M N hn hm hsum

/-- The actual torus automorphism on the ambient stalk restricts along the
chart germ map to the corresponding chart ring automorphism. -/
theorem actualAmbientStalkTorus_comp_chartGerm
    (D : Role → YoungDiagram) (h : GraphDiagramSizes D n m)
    (z : Spec (CommRingCat.of K) ⟶ X)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h)
    (γ : TripleChartRing K L M N →+* ambientStalkAtGraphPoint K hn hm hsum z)
    (hγ : Spec.map (CommRingCat.ofHom γ) ≫ c =
      (Y).fromSpecStalk (j (z (IsLocalRing.closedPoint K))))
    (a b : Kˣ) :
    (actualAmbientStalkTorus K D hn hm h z a b hz).toRingHom.comp γ =
      γ.comp (tripleChartScale K L M N a⁻¹ b⁻¹).toRingHom := by
  let := actualAmbientStalkAlgebra K hn hm z
  let σ := actualAmbientStalkTorusAlgEquiv K D hn hm h z a b hz
  let α := tripleChartScale K L M N a⁻¹ b⁻¹
  let q := CommRingCat.ofHom γ
  let s := CommRingCat.ofHom σ.toRingHom
  let p := CommRingCat.ofHom α.toRingHom
  have hs := actualAmbientStalkTorusAlgEquiv_fromSpecStalk K D hn hm h z a b hz
  have hα := chartTripleInclusion_torus_inverse_parameters K L M N hn hm a b
  have h : Spec.map (q ≫ s) ≫ c = Spec.map (p ≫ q) ≫ c := by
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
    rw [hγ, hα, ← Category.assoc, hγ]
    exact hs
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono c).mp h))

end QtSelection.Geometry.Character
