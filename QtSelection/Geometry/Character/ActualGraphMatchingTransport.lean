import QtSelection.Geometry.Character.ActualGraphMatchingEuler

/-!
# Point and torus compatibility of the actual affine chart germ
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Replication

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000

universe u

variable (K : Type u) [Field K] {n m : ℕ}
variable (L : FerrersIndex.{u} n) (M : FerrersIndex.{u} m) (N : FerrersIndex.{u} (n + m))
variable (hn : 0 < n) (hm : 0 < m)

local notation "R" => TripleChartRing K L M N
local notation "h" => Nat.add_pos_left hn m
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "c" => chartTripleInclusion K L M N hn hm h
local notation "cp" => IsLocalRing.closedPoint K
local notation "CL" => CoordinateRing K (ferrersWords L)
local notation "CM" => CoordinateRing K (ferrersWords M)
local notation "CN" => CoordinateRing K (ferrersWords N)

local instance actualGraphTransportInputRing : CommRing (CL ⊗[K] CM) :=
  @Algebra.TensorProduct.instCommRing K CL CM inferInstance inferInstance inferInstance inferInstance inferInstance
local instance actualGraphTransportInputAlgebra : Algebra K (CL ⊗[K] CM) :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := CL) («B» := CM)
local instance actualGraphTransportChartRing : CommRing R :=
  @Algebra.TensorProduct.instCommRing K (CL ⊗[K] CM) CN
    inferInstance inferInstance inferInstance inferInstance inferInstance
local instance actualGraphTransportChartAlgebra : Algebra K R :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := CL ⊗[K] CM) («B» := CN)

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower
  tripleChartOutput_isScalarTower

variable (z : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm (Nat.add_pos_left hn m))
variable (germ : ActualGraphChartGerm K L M N hn hm z)

local notation "S" => ambientStalkAtGraphPoint K hn hm h z
local notation "T" => Localization.AtPrime (PrimeSpectrum.asIdeal germ.point)
local notation "I" => graphClosureChartIdeal K L M N R hn hm h
local notation "J" => RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.stalkMap (j) (z cp)))

/-- The actual affine-to-stalk coefficient map selected by the chart germ. -/
def actualGraphChartGermRingHom : R →+* S :=
  letI : Add T := (inferInstance : CommRing T).toAdd
  germ.ringEquiv.symm.toRingHom.comp (algebraMap R T)

local notation "f" => actualGraphChartGermRingHom K L M N hn hm z germ

theorem actualGraphChartGermRingHom_flat : (f).Flat := by
  have hLoc : (algebraMap R T).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have hEquiv : germ.ringEquiv.symm.toRingHom.Flat := RingHom.Flat.of_bijective germ.ringEquiv.symm.bijective
  exact hLoc.comp hEquiv

theorem actualGraphChartGermRingHom_map_graphIdeal : (I).map f = J := by
  rw [actualGraphChartGermRingHom, ← Ideal.map_map, ← germ.map_graphIdeal, Ideal.map_map,
    germ.ringEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id]

theorem actualGraphChartGermRingHom_comp_eval
    (q : R →+* K) (hq : Spec.map (CommRingCat.ofHom q) ≫ c = z ≫ j) :
    (ambientStalkPointEval K hn hm h z).comp f = q := by
  have hEval : Spec.map (CommRingCat.ofHom f ≫ Scheme.stalkClosedPointTo (z ≫ j)) =
      Spec.map (CommRingCat.ofHom q) := by
    apply (cancel_mono c).mp
    have hg : Spec.map (CommRingCat.ofHom f) ≫ c =
        (unionGraphAmbient K hn hm h).fromSpecStalk (j (z cp)) := germ.germ
    rw [Spec.map_comp, Category.assoc, hg]
    exact (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (z ≫ j)).trans hq.symm
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hEval)

theorem actualGraphChartGermRingHom_algebraMap (k : K) :
    let : Algebra K S := actualAmbientStalkAlgebra K hn hm z
    f (algebraMap K R k) = algebraMap K S k := by
  let : Algebra K S := actualAmbientStalkAlgebra K hn hm z
  let : Add T := (inferInstance : CommRing T).toAdd
  change germ.ringEquiv.symm (algebraMap R T (algebraMap K R k)) = algebraMap K S k
  rw [← IsScalarTower.algebraMap_apply K R T]
  exact ambientStalkChartGerm_symm_scalar K L M N hn hm z germ.point germ.ringEquiv germ.germ k

variable (D : Role → YoungDiagram) (hD : GraphDiagramSizes D n m)
variable (a b : Kˣ)

theorem actualGraphChartGermRingHom_scale
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm hD) (r : R) :
    f (tripleChartScale K L M N a⁻¹ b⁻¹ r) = actualAmbientStalkTorus K D hn hm hD z a b hz (f r) := by
  have hScale := actualAmbientStalkTorus_comp_chartGerm K L M N hn hm D hD z hz f germ.germ a b
  exact DFunLike.congr_fun hScale.symm r

end QtSelection.Geometry.Character
