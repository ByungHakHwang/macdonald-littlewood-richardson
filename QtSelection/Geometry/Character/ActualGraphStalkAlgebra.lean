import QtSelection.Geometry.AffineBaseStalk
import QtSelection.Geometry.Character.ActualGraphStalkTor
import QtSelection.Geometry.Character.ActualGraphStalkTorus

/-!
# The structural coefficient algebras on the graph stalks
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas


variable (K : Type u) [Field K]
variable {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm hsum)
local notation "X" => globalUnionGraphClosure K hn hm hsum
local notation "Y" => unionGraphAmbient K hn hm hsum
local notation "πX" => globalUnionGraphClosureToBase K hn hm hsum
local notation "πY" => pullback.snd (inputPairToBase K hn hm) (ferrersToBase K hsum) ≫
  ferrersToBase K hsum
local notation "cp" => IsLocalRing.closedPoint K
local notation "S[" w "]" => ambientStalkAtGraphPoint K hn hm hsum w

/-- The coefficient algebra on the ambient Hilbert product stalk. -/
@[instance_reducible] def actualAmbientStalkAlgebra
    (z : Spec (CommRingCat.of K) ⟶ X) : Algebra K S[z] :=
  (structureStalkMap (πY) (j (z cp))).hom.toAlgebra

/-- The coefficient algebra on the stalk of the graph closure. -/
@[instance_reducible] def actualGraphStalkAlgebra
    (z : Spec (CommRingCat.of K) ⟶ X) :
    Algebra K ((X).presheaf.stalk (z cp)) :=
  (structureStalkMap (πX) (z cp)).hom.toAlgebra

/-- The original map of stalks of the closed immersion is an algebra map
over the coefficient ring. -/
def actualAmbientToGraphStalk
    (z : Spec (CommRingCat.of K) ⟶ X) :
    letI := actualAmbientStalkAlgebra K hn hm z
    letI := actualGraphStalkAlgebra K hn hm z
    S[z] →ₐ[K] (X).presheaf.stalk (z cp) := by
  letI := actualAmbientStalkAlgebra K hn hm z
  letI := actualGraphStalkAlgebra K hn hm z
  refine ⟨((j).stalkMap (z cp)).hom, fun k ↦ ?_⟩
  exact DFunLike.congr_fun
    (CommRingCat.hom_ext_iff.mp (structureStalkMap_comp (j) (πY) (z cp))) k

private theorem actualGraphMonomialLift_over_base
    (z : Spec (CommRingCat.of K) ⟶ X)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    z ≫ (πX) = 𝟙 _ := by
  unfold globalUnionGraphClosureToBase
  rw [← Category.assoc, hz, globalGraphMonomialPoint,
    familyTripleToFerrers_snd_assoc, familyToFerrers_over_base]
  change Spec.map (𝟙 (CommRingCat.of K)) = 𝟙 _
  simp

/-- The rational point induces a coefficient algebra map on the graph stalk. -/
def actualGraphStalkPointAlgebraHom
    (z : Spec (CommRingCat.of K) ⟶ X)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    letI := actualGraphStalkAlgebra K hn hm z
    (X).presheaf.stalk (z cp) →ₐ[K] K := by
  letI := actualGraphStalkAlgebra K hn hm z
  refine ⟨(Scheme.stalkClosedPointTo z).hom, fun k ↦ ?_⟩
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
    (structureStalkMap_comp_stalkClosedPointTo (πX) z
      (actualGraphMonomialLift_over_base K D hn hm h z hz))) k

/-- The actual ambient point evaluation is the composite through the
original graph stalk. -/
theorem actualGraphStalkPointAlgebraHom_comp_ambientToGraph
    (z : Spec (CommRingCat.of K) ⟶ X)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    let := actualAmbientStalkAlgebra K hn hm z
    let := actualGraphStalkAlgebra K hn hm z
    ((actualGraphStalkPointAlgebraHom K D hn hm h z hz).comp
      (actualAmbientToGraphStalk K hn hm z)).toRingHom =
        ambientStalkPointEval K hn hm hsum z := by
  let := actualAmbientStalkAlgebra K hn hm z
  let := actualGraphStalkAlgebra K hn hm z
  exact congrArg CommRingCat.Hom.hom (Scheme.stalkClosedPointTo_comp z (j)).symm

private theorem ambientCoordinateChange_over_base (e : PlaneCoordinateAutomorphism K) :
    coordinateChangeUnionAmbient hn hm e ≫ (πY) = (πY) := by
  change (coordinateChangeUnionTransform e n m).ambientMorphism hn hm hn hm ≫
    pullback.snd _ _ ≫ ferrersToBase K hsum = _
  rw [AffineUnionTransform.ambientMorphism_snd_assoc, affineFamilyTransformFerrersMorphism_over_base]

/-- The actual ambient stalk automorphism is an automorphism of the
coefficient algebra. -/
def actualAmbientStalkTorusAlgEquiv
    (z : Spec (CommRingCat.of K) ⟶ X) (a b : Kˣ)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    letI := actualAmbientStalkAlgebra K hn hm z
    S[z] ≃ₐ[K] S[z] := by
  letI := actualAmbientStalkAlgebra K hn hm z
  refine { actualAmbientStalkTorus K D hn hm h z a b hz with commutes' := ?_ }
  intro k
  let i := actualAmbientStalkTorusIso K D hn hm h z a b hz
  have hfix : structureStalkMap (πY) (j (z cp)) ≫ i.hom =
      structureStalkMap (πY) (j (z cp)) := by
    unfold i actualAmbientStalkTorusIso
    apply structureStalkMap_fixedPoint
    exact ambientCoordinateChange_over_base K hn hm (namedScalePlaneEquiv K a b)
  have hg := CommRingCat.hom_ext_iff.mp hfix
  exact DFunLike.congr_fun hg (show (CommRingCat.of K) from k)

/-- Vanishing in the actual graph quotient is invariant under the ambient
stalk torus action. -/
theorem actualAmbientStalkTorusAlgEquiv_ker_iff
    (z : Spec (CommRingCat.of K) ⟶ X) (a b : Kˣ)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) (r : S[z]) :
    let := actualAmbientStalkAlgebra K hn hm z
    let := actualGraphStalkAlgebra K hn hm z
    (actualAmbientToGraphStalk K hn hm z) (actualAmbientStalkTorusAlgEquiv K D hn hm h z a b hz r) = 0 ↔
    (actualAmbientToGraphStalk K hn hm z) r = 0 := by
  let := actualAmbientStalkAlgebra K hn hm z
  let := actualGraphStalkAlgebra K hn hm z
  let α := actualAmbientStalkTorusIso K D hn hm h z a b hz
  let β := actualGraphStalkTorusIso K D hn hm h z a b hz
  have hr := DFunLike.congr_fun
    (CommRingCat.hom_ext_iff.mp (actualGraphStalkTorus_commutes K D hn hm h z a b hz)) r
  change ((j).stalkMap (z cp)).hom (α.hom r) = β.hom (((j).stalkMap (z cp)).hom r) at hr
  change ((j).stalkMap (z cp)).hom (α.hom r) = 0 ↔ ((j).stalkMap (z cp)).hom r = 0
  rw [hr, map_eq_zero_iff β.hom.hom β.commRingCatIsoToRingEquiv.injective]

/-- The ambient stalk algebra automorphism induces the actual torus action
on the morphism from the spectrum of the stalk. -/
theorem actualAmbientStalkTorusAlgEquiv_fromSpecStalk
    (z : Spec (CommRingCat.of K) ⟶ X) (a b : Kˣ)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    let := actualAmbientStalkAlgebra K hn hm z
    Spec.map (CommRingCat.ofHom (actualAmbientStalkTorusAlgEquiv K D hn hm h z a b hz).toRingHom) ≫
        (Y).fromSpecStalk (j (z cp)) =
      (Y).fromSpecStalk (j (z cp)) ≫ coordinateChangeUnionAmbient hn hm (namedScalePlaneEquiv K a b) := by
  let := actualAmbientStalkAlgebra K hn hm z
  change Spec.map (actualAmbientStalkTorusIso K D hn hm h z a b hz).hom ≫
    (Y).fromSpecStalk (j (z cp)) = _
  unfold actualAmbientStalkTorusIso
  apply fixedPointStalkIso_fromSpecStalk

/-- The point of the ambient stalk algebra remains fixed under the
geometric coefficient-algebra automorphism. -/
theorem actualAmbientStalkTorusAlgEquiv_fixed_point
    (z : Spec (CommRingCat.of K) ⟶ X) (a b : Kˣ)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    let := actualAmbientStalkAlgebra K hn hm z
    let := actualGraphStalkAlgebra K hn hm z
    let e := (actualGraphStalkPointAlgebraHom K D hn hm h z hz).comp
      (actualAmbientToGraphStalk K hn hm z)
    e.comp (actualAmbientStalkTorusAlgEquiv K D hn hm h z a b hz).toAlgHom = e := by
  let := actualAmbientStalkAlgebra K hn hm z
  let := actualGraphStalkAlgebra K hn hm z
  let e := (actualGraphStalkPointAlgebraHom K D hn hm h z hz).comp
    (actualAmbientToGraphStalk K hn hm z)
  let σ := actualAmbientStalkTorusAlgEquiv K D hn hm h z a b hz
  apply AlgHom.toRingHom_injective
  change e.toRingHom.comp σ.toRingHom = e.toRingHom
  have hEval : e.toRingHom = ambientStalkPointEval K hn hm hsum z :=
    actualGraphStalkPointAlgebraHom_comp_ambientToGraph K D hn hm h z hz
  rw [hEval]
  exact CommRingCat.hom_ext_iff.mp (actualAmbientStalkTorus_point K D hn hm h z a b hz)

end QtSelection.Geometry.Replication
