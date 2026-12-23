import QtSelection.Geometry.MonomialChart.Atlas.BaseChange
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.RelativeProduct
import QtSelection.Geometry.AffineFamily.CoordinateChange.Scheme

/-!
# Flat coefficient base change of the union graph

Changing coefficients identifies the relative products and their disjoint
opens. They carry the same disjoint-union morphism after forgetting the
enlarged base. The scheme-theoretic graph closure then commutes with flat
base change.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Replication
open QuadraticChart (PlaneVar)

universe u

set_option backward.isDefEq.respectTransparency false

variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T]
variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

local notation "q" => Spec.algebraMap S T
local notation "hsum" => Nat.add_pos_left hn m

/-- Forget the enlarged coefficient base on the pair of input Hilbert schemes. -/
def inputPairCoefficientMap : inputPair T hn hm ⟶ inputPair S hn hm :=
  pullback.map (ferrersToBase T hn) (ferrersToBase T hm)
    (ferrersToBase S hn) (ferrersToBase S hm)
    (ferrersCoefficientMap S T hn) (ferrersCoefficientMap S T hm) q
    (ferrersCoefficientMap_over_base S T hn).symm (ferrersCoefficientMap_over_base S T hm).symm

/-- The relative pair of Hilbert schemes commutes with coefficient base change. -/
theorem isPullback_inputPairCoefficientMap :
    IsPullback (inputPairCoefficientMap S T hn hm) (inputPairToBase T hn hm)
      (inputPairToBase S hn hm) q :=
  (isPullback_ferrersCoefficientMap S T hn).relativeProduct (isPullback_ferrersCoefficientMap S T hm)

private abbrev unionAmbientToBase (S : Type u) [CommRing S] :
    unionGraphAmbient S hn hm hsum ⟶ Spec (CommRingCat.of S) :=
  pullback.fst _ _ ≫ inputPairToBase S hn hm

/-- Forget the enlarged coefficient base on the ambient product of three Hilbert schemes. -/
def unionAmbientCoefficientMap :
    unionGraphAmbient T hn hm hsum ⟶ unionGraphAmbient S hn hm hsum :=
  pullback.map (inputPairToBase T hn hm) (ferrersToBase T hsum)
    (inputPairToBase S hn hm) (ferrersToBase S hsum)
    (inputPairCoefficientMap S T hn hm) (ferrersCoefficientMap S T hsum) q
    (isPullback_inputPairCoefficientMap S T hn hm).w.symm
    (ferrersCoefficientMap_over_base S T hsum).symm

/-- The ambient triple product commutes with coefficient base change. -/
theorem isPullback_unionAmbientCoefficientMap :
    IsPullback (unionAmbientCoefficientMap S T hn hm) (unionAmbientToBase hn hm T)
      (unionAmbientToBase hn hm S) q :=
  (isPullback_inputPairCoefficientMap S T hn hm).relativeProduct
    (isPullback_ferrersCoefficientMap S T hsum)

section AffinePoints

variable {A : Type u} [CommRing A] [Algebra S A] [Algebra T A] [IsScalarTower S T A]
  (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)

@[reassoc]
theorem familyPairToFerrers_comp_inputPairCoefficientMap :
    familyPairToFerrers (S := T) hn hm F G ≫ inputPairCoefficientMap S T hn hm =
      familyPairToFerrers (S := S) hn hm F G := by
  apply pullback.hom_ext
  · rw [Category.assoc, inputPairCoefficientMap, pullback.lift_fst, familyPairToFerrers_fst_assoc,
      familyToFerrers_comp_ferrersCoefficientMap, familyPairToFerrers_fst]
  · rw [Category.assoc, inputPairCoefficientMap, pullback.lift_snd, familyPairToFerrers_snd_assoc,
      familyToFerrers_comp_ferrersCoefficientMap, familyPairToFerrers_snd]

@[reassoc]
theorem familyTripleToFerrers_comp_unionAmbientCoefficientMap (H : AffineFamily PlaneVar A (n + m)) :
    familyTripleToFerrers (S := T) hn hm F G H ≫ unionAmbientCoefficientMap S T hn hm =
      familyTripleToFerrers (S := S) hn hm F G H := by
  apply pullback.hom_ext
  · rw [Category.assoc, unionAmbientCoefficientMap, pullback.lift_fst, familyTripleToFerrers_fst_assoc,
      familyPairToFerrers_comp_inputPairCoefficientMap, familyTripleToFerrers_fst]
  · rw [Category.assoc, unionAmbientCoefficientMap, pullback.lift_snd, familyTripleToFerrers_snd_assoc,
      familyToFerrers_comp_ferrersCoefficientMap, familyTripleToFerrers_snd]

end AffinePoints

private theorem exists_familyPairOfPoint {A : Type u} [CommRing A] [Algebra T A]
    (a : Spec (CommRingCat.of A) ⟶ inputPair T hn hm)
    (ha : a ≫ inputPairToBase T hn hm = Spec.algebraMap T A) :
    ∃ (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m),
      familyPairToFerrers (S := T) hn hm F G = a := by
  have h₁ : (a ≫ pullback.fst _ _) ≫ ferrersToBase T hn = Spec.algebraMap T A := by
    simpa only [Category.assoc] using ha
  have h₂ : (a ≫ pullback.snd _ _) ≫ ferrersToBase T hm = Spec.algebraMap T A := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, h₁]
  obtain ⟨F, hF⟩ := exists_familyToFerrers_eq hn _ h₁
  obtain ⟨G, hG⟩ := exists_familyToFerrers_eq hm _ h₂
  refine ⟨F, G, pullback.hom_ext ?_ ?_⟩
  · rw [familyPairToFerrers_fst, hF]
  · rw [familyPairToFerrers_snd, hG]

/-- The open of disjoint pairs is pulled back from the original coefficient scheme. -/
theorem inputPairCoefficientMap_preimage_disjoint :
    inputPairCoefficientMap S T hn hm ⁻¹ᵁ disjointPairOpen S hn hm = disjointPairOpen T hn hm := by
  apply TopologicalSpace.Opens.ext
  ext x
  let P := inputPair T hn hm
  obtain ⟨i, y, rfl⟩ := P.affineOpenCover.openCover.exists_eq x
  change P.affineOpenCover.I₀ at i
  let A := P.affineOpenCover.X i
  let a := P.affineOpenCover.f i
  let _ : Algebra T A := affinePointAlgebra (a ≫ inputPairToBase T hn hm)
  let _ : Algebra S A := ((algebraMap T A).comp (algebraMap S T)).toAlgebra
  let _ : IsScalarTower S T A := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨F, G, ha⟩ := exists_familyPairOfPoint T hn hm (A := A) a (affinePointAlgebra_map _).symm
  have hh : a ⁻¹ᵁ (inputPairCoefficientMap S T hn hm ⁻¹ᵁ disjointPairOpen S hn hm) =
      a ⁻¹ᵁ disjointPairOpen T hn hm := by
    rw [← Scheme.Hom.comp_preimage, ← ha, familyPairToFerrers_comp_inputPairCoefficientMap,
      familyPairToFerrers_preimage_disjointPairOpen, familyPairToFerrers_preimage_disjointPairOpen]
  change y ∈ a ⁻¹ᵁ (inputPairCoefficientMap S T hn hm ⁻¹ᵁ disjointPairOpen S hn hm) ↔
    y ∈ a ⁻¹ᵁ disjointPairOpen T hn hm
  rw [hh]

private def disjointPairPreimageIso :
    (disjointPairOpen T hn hm : Scheme) ≅
      (inputPairCoefficientMap S T hn hm ⁻¹ᵁ disjointPairOpen S hn hm : Scheme) :=
  (inputPair T hn hm).isoOfEq (inputPairCoefficientMap_preimage_disjoint S T hn hm).symm

/-- The coefficient map on the disjoint open. -/
def disjointPairCoefficientMap : (disjointPairOpen T hn hm : Scheme) ⟶ disjointPairOpen S hn hm :=
  (disjointPairPreimageIso S T hn hm).hom ≫
    (inputPairCoefficientMap S T hn hm ∣_ disjointPairOpen S hn hm)

/-- The disjoint open forms a pullback square with the input pair. -/
theorem isPullback_disjointPairCoefficientMap :
    IsPullback (disjointPairCoefficientMap S T hn hm) (disjointPairOpen T hn hm).ι
      (disjointPairOpen S hn hm).ι (inputPairCoefficientMap S T hn hm) := by
  have hi : IsPullback (disjointPairPreimageIso S T hn hm).hom (disjointPairOpen T hn hm).ι
      (inputPairCoefficientMap S T hn hm ⁻¹ᵁ disjointPairOpen S hn hm).ι (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [disjointPairPreimageIso, Scheme.isoOfEq_hom_ι, Category.comp_id]⟩
  simpa only [disjointPairCoefficientMap, Category.id_comp] using
    hi.paste_horiz (isPullback_morphismRestrict (inputPairCoefficientMap S T hn hm)
      (disjointPairOpen S hn hm))

@[reassoc (attr := simp)]
theorem disjointPairCoefficientMap_comp :
    disjointPairCoefficientMap S T hn hm ≫ (disjointPairOpen S hn hm).ι =
      (disjointPairOpen T hn hm).ι ≫ inputPairCoefficientMap S T hn hm :=
  (isPullback_disjointPairCoefficientMap S T hn hm).w

/-- Forgetting the enlarged coefficient base commutes with disjoint union. -/
theorem disjointPairCoefficientMap_comp_globalUnionToFerrers :
    disjointPairCoefficientMap S T hn hm ≫ globalUnionToFerrers S hn hm hsum =
      globalUnionToFerrers T hn hm hsum ≫ ferrersCoefficientMap S T hsum := by
  apply schemeHom_ext_of_affine
  intro A a
  let p := a ≫ (disjointPairOpen T hn hm).ι ≫ inputPairToBase T hn hm
  let _ : Algebra T A := affinePointAlgebra p
  let _ : Algebra S A := ((algebraMap T A).comp (algebraMap S T)).toAlgebra
  let _ : IsScalarTower S T A := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨F, G, hc, ha⟩ := exists_familyPairToDisjointOpen_eq (R := A) hn hm a
    (affinePointAlgebra_map p).symm
  have hLift : a ≫ disjointPairCoefficientMap S T hn hm =
      familyPairToDisjointOpen (S := S) hn hm F G hc := by
    apply (cancel_mono (disjointPairOpen S hn hm).ι).mp
    rw [Category.assoc, disjointPairCoefficientMap_comp, ← ha,
      familyPairToDisjointOpen_comp_assoc, familyPairToFerrers_comp_inputPairCoefficientMap,
      familyPairToDisjointOpen_comp]
  rw [← Category.assoc, hLift, familyPairToDisjointOpen_comp_globalUnionToFerrers, ← ha,
    familyPairToDisjointOpen_comp_globalUnionToFerrers_assoc, familyToFerrers_comp_ferrersCoefficientMap]

/-- The disjoint-union graph is pulled back from the original coefficient scheme. -/
theorem isPullback_globalUnionGraphMap_coefficient :
    IsPullback (disjointPairCoefficientMap S T hn hm) (globalUnionGraphMap T hn hm hsum)
      (globalUnionGraphMap S hn hm hsum) (unionAmbientCoefficientMap S T hn hm) := by
  have hComm : disjointPairCoefficientMap S T hn hm ≫ globalUnionGraphMap S hn hm hsum =
      globalUnionGraphMap T hn hm hsum ≫ unionAmbientCoefficientMap S T hn hm := by
    apply pullback.hom_ext
    · simp only [Category.assoc, unionAmbientCoefficientMap, pullback.lift_fst,
        globalUnionGraphMap_fst, globalUnionGraphMap_fst_assoc, disjointPairCoefficientMap_comp]
    · simp only [Category.assoc, unionAmbientCoefficientMap, pullback.lift_snd,
        globalUnionGraphMap_snd, globalUnionGraphMap_snd_assoc,
        disjointPairCoefficientMap_comp_globalUnionToFerrers]
  have hBase : IsPullback (disjointPairCoefficientMap S T hn hm)
      (globalUnionGraphMap T hn hm hsum ≫ unionAmbientToBase hn hm T)
      (globalUnionGraphMap S hn hm hsum ≫ unionAmbientToBase hn hm S) q := by
    simpa only [unionAmbientToBase, globalUnionGraphMap_fst_assoc] using
      (isPullback_disjointPairCoefficientMap S T hn hm).paste_vert (isPullback_inputPairCoefficientMap S T hn hm)
  exact hBase.of_bot hComm (isPullback_unionAmbientCoefficientMap S T hn hm)

section FlatBaseChange

variable [IsNoetherianRing S] [Flat (Spec.algebraMap S T)]

private instance unionAmbientCoefficientMap_flat : Flat (unionAmbientCoefficientMap S T hn hm) := by
  rw [← (isPullback_unionAmbientCoefficientMap S T hn hm).isoPullback_hom_fst]
  infer_instance

omit [IsNoetherianRing S] [Flat q] in
private theorem globalUnionGraphMap_coefficient_ker :
    (globalUnionGraphMap T hn hm hsum).ker =
      (pullback.snd (globalUnionGraphMap S hn hm hsum) (unionAmbientCoefficientMap S T hn hm)).ker := by
  rw [← (isPullback_globalUnionGraphMap_coefficient S T hn hm).isoPullback_hom_snd,
    Scheme.Hom.ker_comp_of_isIso]

/-- The scheme-theoretic graph closure commutes with flat coefficient base change. -/
def globalUnionGraphClosureCoefficientIso :
    globalUnionGraphClosure T hn hm hsum ≅ pullback (unionAmbientCoefficientMap S T hn hm)
      (globalUnionGraphMap S hn hm hsum).imageι :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme (globalUnionGraphMap_coefficient_ker S T hn hm)) ≪≫
    schematicImagePullbackIso (unionAmbientCoefficientMap S T hn hm) (globalUnionGraphMap S hn hm hsum)

@[reassoc (attr := simp)]
theorem globalUnionGraphClosureCoefficientIso_hom_fst :
    (globalUnionGraphClosureCoefficientIso S T hn hm).hom ≫ pullback.fst _ _ =
      (globalUnionGraphMap T hn hm hsum).imageι := by
  let j := globalUnionGraphMap T hn hm hsum
  let b := pullback.snd (globalUnionGraphMap S hn hm hsum) (unionAmbientCoefficientMap S T hn hm)
  have transport {I J : (unionGraphAmbient T hn hm hsum).IdealSheafData} (h : I = J) :
      (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι = I.subschemeι := by
    subst J
    simp
  simpa only [globalUnionGraphClosureCoefficientIso, Iso.trans_hom, Category.assoc,
    schematicImagePullbackIso_hom_fst, j, b] using
    transport (globalUnionGraphMap_coefficient_ker S T hn hm)

variable {A : Type u} [CommRing A] [Algebra S A] [Algebra T A] [IsScalarTower S T A]
  (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m) (H : AffineFamily PlaneVar A (n + m))

/-- Over a flat enlarged coefficient base, the same affine triple factors through either graph. -/
theorem factorsThroughUnionGraph_coefficient_iff :
    FactorsThroughUnionGraph (S := T) hn hm F G H ↔ FactorsThroughUnionGraph (S := S) hn hm F G H := by
  let e := globalUnionGraphClosureCoefficientIso S T hn hm
  let X := unionAmbientCoefficientMap S T hn hm
  let jS := (globalUnionGraphMap S hn hm hsum).imageι
  let jT := (globalUnionGraphMap T hn hm hsum).imageι
  have he : e.hom ≫ pullback.fst X jS = jT := globalUnionGraphClosureCoefficientIso_hom_fst S T hn hm
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a ≫ e.hom ≫ pullback.snd X jS, ?_⟩
    change (a ≫ e.hom ≫ pullback.snd X jS) ≫ jS = _
    calc
      _ = a ≫ e.hom ≫ pullback.fst X jS ≫ X := by
        simp only [Category.assoc, pullback.condition]
      _ = (a ≫ jT) ≫ X := by
        simpa only [Category.assoc] using congrArg (fun f ↦ a ≫ f ≫ X) he
      _ = _ := by
        rw [show a ≫ jT = _ from ha]
        exact familyTripleToFerrers_comp_unionAmbientCoefficientMap S T hn hm F G H
  · rintro ⟨a, ha⟩
    have hc : familyTripleToFerrers (S := T) hn hm F G H ≫ X = a ≫ jS := by
      change _ ≫ unionAmbientCoefficientMap S T hn hm = a ≫ jS
      rw [familyTripleToFerrers_comp_unionAmbientCoefficientMap]
      exact ha.symm
    refine ⟨pullback.lift _ _ hc ≫ e.inv, ?_⟩
    change _ ≫ jT = _
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]

/-- A coordinate automorphism defined over a flat coefficient algebra preserves
the original graph on affine test algebras over the enlarged base. -/
theorem factorsThroughUnionGraph_coordinateChange_flat_iff (e : PlaneCoordinateAutomorphism T) :
    FactorsThroughUnionGraph (S := S) hn hm
        (F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap T A) e))
        (G.coordinateChange (PolynomialCoordinateChange.extend (algebraMap T A) e))
        (H.coordinateChange (PolynomialCoordinateChange.extend (algebraMap T A) e)) ↔
      FactorsThroughUnionGraph (S := S) hn hm F G H := by
  rw [← factorsThroughUnionGraph_coefficient_iff S T hn hm
      (F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap T A) e))
      (G.coordinateChange (PolynomialCoordinateChange.extend (algebraMap T A) e))
      (H.coordinateChange (PolynomialCoordinateChange.extend (algebraMap T A) e)),
    ← factorsThroughUnionGraph_coefficient_iff S T hn hm F G H]
  exact factorsThroughUnionGraph_coordinateChange_iff (S := T) hn hm F G H e

end FlatBaseChange

end QtSelection.Geometry.MonomialChart.Atlas
