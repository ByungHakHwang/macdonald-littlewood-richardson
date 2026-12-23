import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.AffineFamilies
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTripleDistinct
import QtSelection.Geometry.Punctual.ProductBaseChangePullback
import QtSelection.Geometry.Punctual.OrderedTripleEquations
import QtSelection.Geometry.Punctual.ChartBaseMatching
import QtSelection.Geometry.Punctual.TensorMatchingQuotient

/-!
# Base change of the isospectral triple to an affine Hilbert chart
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Punctual MvPolynomial

universe u

noncomputable section

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "S" => Spec (CommRingCat.of R)
local notation "pairBase" => pullback.fst (isospectralToBase K hn)
  (isospectralToBase K hm) ≫ isospectralToBase K hn
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

private abbrev affineTensorRing (Q T U : Type u) [CommRing Q] [CommRing T] [CommRing U]
    [Algebra Q T] [Algebra Q U] : CommRingCat.{u} := CommRingCat.of (T ⊗[Q] U)

private def affineTensorFst (Q T U : Type u) [CommRing Q] [CommRing T] [CommRing U]
    [Algebra Q T] [Algebra Q U] :
    Spec (affineTensorRing Q T U) ⟶ Spec (CommRingCat.of T) :=
  Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[Q] U)))

private def affineTensorSnd (Q T U : Type u) [CommRing Q] [CommRing T] [CommRing U]
    [Algebra Q T] [Algebra Q U] :
    Spec (affineTensorRing Q T U) ⟶ Spec (CommRingCat.of U) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : U →ₐ[Q] T ⊗[Q] U).toRingHom)

@[instance_reducible]
private def affineTensorAlgebra (Q T U : Type u) [CommRing Q] [CommRing T] [CommRing U]
    [Algebra Q T] [Algebra Q U] : Algebra Q (affineTensorRing Q T U) :=
  inferInstanceAs (Algebra Q (T ⊗[Q] U))

private def affineTensorLeftAlg (Q T U : Type u) [CommRing Q] [CommRing T] [CommRing U]
    [Algebra Q T] [Algebra Q U] :
    let _ := affineTensorAlgebra Q T U
    T →ₐ[Q] (affineTensorRing Q T U) :=
  (Algebra.TensorProduct.includeLeft : T →ₐ[Q] T ⊗[Q] U)

private def affineTensorRightAlg (Q T U : Type u) [CommRing Q] [CommRing T] [CommRing U]
    [Algebra Q T] [Algebra Q U] :
    let _ := affineTensorAlgebra Q T U
    U →ₐ[Q] (affineTensorRing Q T U) :=
  (Algebra.TensorProduct.includeRight : U →ₐ[Q] T ⊗[Q] U)

private def affineTensorToBase (Q T U : Type u) [CommRing Q] [CommRing T] [CommRing U]
    [Algebra Q T] [Algebra Q U] :
    Spec (affineTensorRing Q T U) ⟶ Spec (CommRingCat.of Q) :=
  Spec.algebraMap Q (T ⊗[Q] U)

private theorem pullbackSpecIso_inv_fst_toBase (Q T U : Type u)
    [CommRing Q] [CommRing T] [CommRing U] [Algebra Q T] [Algebra Q U] :
    (pullbackSpecIso Q T U).inv ≫ pullback.fst _ _ ≫ Spec.algebraMap Q T =
      affineTensorToBase Q T U := by
  rw [pullbackSpecIso_inv_fst'_assoc]
  exact spec_algebraMap_comp Q T (T ⊗[Q] U)

private abbrev hilbertChartPoint {d : ℕ} (F : FerrersIndex.{u} d) (hd : 0 < d)
    [Algebra (CoordinateRing K (ferrersWords F)) R] : S ⟶ ferrersScheme K hd :=
  Spec.algebraMap (CoordinateRing K (ferrersWords F)) R ≫ ferrersChartInclusion K hd F

omit [Algebra ℚ K] in
private theorem hilbertChartPoint_over_base {d : ℕ} (F : FerrersIndex.{u} d) (hd : 0 < d)
    [Algebra (CoordinateRing K (ferrersWords F)) R]
    [IsScalarTower K (CoordinateRing K (ferrersWords F)) R] :
    hilbertChartPoint K R F hd ≫ ferrersToBase K hd = Spec.algebraMap K R := by
  rw [hilbertChartPoint, Category.assoc,
    chartInGlued_comp_gluedToBase K ferrersWords (ferrersWords_hasOne hd) F]
  exact spec_algebraMap_comp K (CoordinateRing K (ferrersWords F)) R

private abbrev orderedChartPoint {d : ℕ} (F : FerrersIndex.{u} d) (hd : 0 < d)
    [Algebra (CoordinateRing K (ferrersWords F)) R] :
    Spec (CommRingCat.of (orderedChartFiberRing K F R)) ⟶ isospectralHilbertScheme K hd :=
  (isospectralChartFiberCoordinateIso K F R hd).inv ≫
    pullback.snd (hilbertChartPoint K R F hd) (isospectralToHilbert K hd)

omit [Algebra K R] in
private theorem orderedChartPoint_isPullback {d : ℕ} (F : FerrersIndex.{u} d) (hd : 0 < d)
    [Algebra (CoordinateRing K (ferrersWords F)) R] :
    IsPullback (Spec.algebraMap R (orderedChartFiberRing K F R)) (orderedChartPoint K R F hd)
      (hilbertChartPoint K R F hd) (isospectralToHilbert K hd) := by
  let e := isospectralChartFiberCoordinateIso K F R hd
  refine IsPullback.of_iso_pullback ⟨?_⟩ e.symm
    (isospectralChartFiberCoordinateIso_inv_fst K F R hd) rfl
  change Spec.algebraMap R (orderedChartFiberRing K F R) ≫
    hilbertChartPoint K R F hd = (e.inv ≫ pullback.snd _ _) ≫ isospectralToHilbert K hd
  rw [← isospectralChartFiberCoordinateIso_inv_fst K F R hd]
  simp only [e, Category.assoc, pullback.condition]

/-- The two input Hilbert chart maps, combined over the coefficient field. -/
def hilbertChartInputPair : S ⟶ inputPair K hn hm :=
  pullback.lift (hilbertChartPoint K R D hn) (hilbertChartPoint K R E hm)
    ((hilbertChartPoint_over_base K R D hn).trans (hilbertChartPoint_over_base K R E hm).symm)

omit [Algebra ℚ K] in
private theorem hilbertChartInputPair_over_base :
    hilbertChartInputPair K D E R hn hm ≫ inputPairToBase K hn hm = Spec.algebraMap K R := by
  rw [inputPairToBase, ← Category.assoc, hilbertChartInputPair, pullback.lift_fst,
    hilbertChartPoint_over_base]

/-- The three Hilbert families define their actual map to the graph ambient. -/
def hilbertChartTriple : S ⟶ unionGraphAmbient K hn hm h :=
  pullback.lift (hilbertChartInputPair K D E R hn hm) (hilbertChartPoint K R L h)
    ((hilbertChartInputPair_over_base K D E R hn hm).trans (hilbertChartPoint_over_base K R L h).symm)

omit [Algebra ℚ K] in
/-- The actual affine chart triple is the point classified by its three
embedded affine families. -/
theorem hilbertChartTriple_eq_familyTriplePoint :
    hilbertChartTriple K D E L R hn hm h =
      familyTriplePoint («S» := K) hn hm h
        (chartAffineFamily (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) R) (by simp))
        (chartAffineFamily (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords E)) R) (by simp))
        (chartAffineFamily (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords L)) R) (by simp)) := by
  apply pullback.hom_ext
  · rw [hilbertChartTriple, pullback.lift_fst, familyTriplePoint_fst]
    apply pullback.hom_ext
    · rw [hilbertChartInputPair, pullback.lift_fst, familyInputPair_fst, chartAffineFamily_toFerrers]
      rfl
    · rw [hilbertChartInputPair, pullback.lift_snd, familyInputPair_snd, chartAffineFamily_toFerrers]
      rfl
  · rw [hilbertChartTriple, pullback.lift_snd, familyTriplePoint_snd, chartAffineFamily_toFerrers]
    rfl

/-- The actual ordered input tensor maps to the two isospectral factors. -/
def affineOrderedInputPair : Spec (CommRingCat.of (A ⊗[R] B)) ⟶ isospectralPair K hn hm :=
  (pullbackSpecIso R A B).inv ≫
    productOfPullbacksMap (ferrersToBase K hn) (ferrersToBase K hm)
      (orderedChartPoint_isPullback K R D hn) (orderedChartPoint_isPullback K R E hm)
      ((hilbertChartPoint_over_base K R D hn).trans (hilbertChartPoint_over_base K R E hm).symm)

/-- The ordered input tensor is the actual affine base change of the ordered input pair. -/
theorem affineOrderedInputPair_isPullback :
    IsPullback (Spec.algebraMap R (A ⊗[R] B)) (affineOrderedInputPair K D E R hn hm)
      (hilbertChartInputPair K D E R hn hm) (isospectralPairToHilbert K hn hm) := by
  let P := isPullback_productOfPullbacks (ferrersToBase K hn) (ferrersToBase K hm)
    (orderedChartPoint_isPullback K R D hn) (orderedChartPoint_isPullback K R E hm)
    ((hilbertChartPoint_over_base K R D hn).trans (hilbertChartPoint_over_base K R E hm).symm)
  refine P.of_iso' (pullbackSpecIso R A B).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, pullbackSpecIso_inv_fst'_assoc]
    exact spec_algebraMap_comp R A (A ⊗[R] B)
  · simp [affineOrderedInputPair]
  · simp [hilbertChartInputPair]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl

private theorem isospectralPairToBase_eq :
    pairBase = isospectralPairToHilbert K hn hm ≫ inputPairToBase K hn hm := by
  rw [inputPairToBase, isospectralPairToHilbert_fst_assoc]
  rfl

private def tripleBaseComparison :
    isospectralTriple K hn hm h ≅
      pullback (isospectralPairToHilbert K hn hm ≫ inputPairToBase K hn hm)
        (isospectralToHilbert K h ≫ ferrersToBase K h) :=
  pullback.congrHom (isospectralPairToBase_eq K hn hm) rfl

private theorem tripleBaseComparison_hom_comp :
    (tripleBaseComparison K hn hm h).hom ≫ relativeProductMap (inputPairToBase K hn hm)
      (ferrersToBase K h) (isospectralPairToHilbert K hn hm) (isospectralToHilbert K h) =
      isospectralTripleToAmbient K hn hm h := by
  apply pullback.hom_ext
  · simp only [Category.assoc, relativeProductMap, pullback.lift_fst,
      tripleBaseComparison, pullback.congrHom_hom, pullback.lift_fst_assoc, Category.id_comp,
      isospectralTripleToAmbient, pullback.map]
  · simp only [Category.assoc, relativeProductMap, pullback.lift_snd,
      tripleBaseComparison, pullback.congrHom_hom, pullback.lift_snd_assoc, Category.id_comp,
      isospectralTripleToAmbient, pullback.map]

/-- The tensor of the three ordered chart rings maps to the actual ambient triple. -/
def isospectralTripleHilbertChart :
    Spec (affineTensorRing R (A ⊗[R] B) C) ⟶ isospectralTriple K hn hm h :=
  (pullbackSpecIso R (A ⊗[R] B) C).inv ≫
    productOfPullbacksMap (inputPairToBase K hn hm) (ferrersToBase K h)
      (affineOrderedInputPair_isPullback K D E R hn hm) (orderedChartPoint_isPullback K R L h)
      ((hilbertChartInputPair_over_base K D E R hn hm).trans (hilbertChartPoint_over_base K R L h).symm) ≫
    (tripleBaseComparison K hn hm h).inv

set_option backward.isDefEq.respectTransparency false in
/-- The three ordered chart rings give the actual pullback over the triple
of Hilbert charts. -/
theorem isospectralTripleHilbertChart_isPullback :
    IsPullback (affineTensorToBase R (A ⊗[R] B) C)
      (isospectralTripleHilbertChart K D E L R hn hm h) (hilbertChartTriple K D E L R hn hm h)
      (isospectralTripleToAmbient K hn hm h) := by
  let P := isPullback_productOfPullbacks (inputPairToBase K hn hm) (ferrersToBase K h)
    (affineOrderedInputPair_isPullback K D E R hn hm) (orderedChartPoint_isPullback K R L h)
    ((hilbertChartInputPair_over_base K D E R hn hm).trans (hilbertChartPoint_over_base K R L h).symm)
  refine P.of_iso' (pullbackSpecIso R (A ⊗[R] B) C).symm (Iso.refl _)
    (tripleBaseComparison K hn hm h) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Category.assoc] using
      pullbackSpecIso_inv_fst_toBase R (A ⊗[R] B) C
  · simp [isospectralTripleHilbertChart, Category.assoc]
  · simp [hilbertChartTriple]
  · simpa using tripleBaseComparison_hom_comp K hn hm h

@[reassoc]
private theorem affineOrderedInputPair_fst :
    affineOrderedInputPair K D E R hn hm ≫ pullback.fst _ _ =
      affineTensorFst R A B ≫ orderedChartPoint K R D hn := by
  simp only [affineOrderedInputPair, productOfPullbacksMap, Category.assoc, pullback.lift_fst,
    pullbackSpecIso_inv_fst'_assoc]
  rfl

@[reassoc]
private theorem affineOrderedInputPair_snd :
    affineOrderedInputPair K D E R hn hm ≫ pullback.snd _ _ =
      affineTensorSnd R A B ≫ orderedChartPoint K R E hm := by
  simp only [affineOrderedInputPair, productOfPullbacksMap, Category.assoc, pullback.lift_snd,
    pullbackSpecIso_inv_snd_assoc]
  rfl

/-- The first ordered projection in the original affine fibre coordinates. -/
theorem affineOrderedInputPair_fst_spec :
    affineOrderedInputPair K D E R hn hm ≫ pullback.fst (isospectralToBase K hn) (isospectralToBase K hm) =
      Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] B))) ≫
        (isospectralChartFiberCoordinateIso K D R hn).inv ≫
        pullback.snd (Spec.algebraMap (CoordinateRing K (ferrersWords D)) R ≫ ferrersChartInclusion K hn D)
          (isospectralToHilbert K hn) :=
  affineOrderedInputPair_fst K D E R hn hm

/-- The second ordered projection in the original affine fibre coordinates. -/
theorem affineOrderedInputPair_snd_spec :
    affineOrderedInputPair K D E R hn hm ≫ pullback.snd (isospectralToBase K hn) (isospectralToBase K hm) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom) ≫
        (isospectralChartFiberCoordinateIso K E R hm).inv ≫
        pullback.snd (Spec.algebraMap (CoordinateRing K (ferrersWords E)) R ≫ ferrersChartInclusion K hm E)
          (isospectralToHilbert K hm) :=
  affineOrderedInputPair_snd K D E R hn hm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem isospectralTripleHilbertChart_fst :
    isospectralTripleHilbertChart K D E L R hn hm h ≫
      pullback.fst pairBase (isospectralToBase K h) =
      affineTensorFst R (A ⊗[R] B) C ≫ affineOrderedInputPair K D E R hn hm := by
  simp [isospectralTripleHilbertChart, Category.assoc, tripleBaseComparison,
    pullback.congrHom_inv, pullback.map, productOfPullbacksMap, affineTensorFst]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem isospectralTripleHilbertChart_snd :
    isospectralTripleHilbertChart K D E L R hn hm h ≫
      pullback.snd pairBase (isospectralToBase K h) =
      affineTensorSnd R (A ⊗[R] B) C ≫ orderedChartPoint K R L h := by
  simp [isospectralTripleHilbertChart, Category.assoc, tripleBaseComparison,
    pullback.congrHom_inv, pullback.map, productOfPullbacksMap, affineTensorSnd]

/-- The actual ordered triple over an affine Hilbert-chart morphism is the
affine quotient of the tensor of all three ordered chart rings by its coordinate equations. -/
def orderedUnionTripleOverHilbertChartSpecIso :
    pullback (hilbertChartTriple K D E L R hn hm h) (orderedUnionTripleToAmbient K hn hm h) ≅
      Spec (CommRingCat.of ((affineTensorRing R (A ⊗[R] B) C) ⧸
        orderedUnionTripleChartIdeal K hn hm h (isospectralTripleHilbertChart K D E L R hn hm h))) := by
  let c := isospectralTripleHilbertChart K D E L R hn hm h
  let h₁ := IsPullback.of_hasPullback c (orderedUnionTripleInclusion K hn hm h)
  let h₂ := isospectralTripleHilbertChart_isPullback K D E L R hn hm h
  exact (h₁.flip.paste_vert h₂.flip).flip.isoPullback.symm ≪≫ orderedUnionTripleChartSpecIso K hn hm h c

set_option backward.isDefEq.respectTransparency false in
/-- The projection of the affine ordered quotient to its coefficient chart is the scalar map. -/
@[reassoc]
theorem orderedUnionTripleOverHilbertChartSpecIso_inv_fst :
    (orderedUnionTripleOverHilbertChartSpecIso K D E L R hn hm h).inv ≫
      pullback.fst (hilbertChartTriple K D E L R hn hm h) (orderedUnionTripleToAmbient K hn hm h) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (orderedUnionTripleChartIdeal K hn hm h (isospectralTripleHilbertChart K D E L R hn hm h)))) ≫
          affineTensorToBase R (A ⊗[R] B) C := by
  let c := isospectralTripleHilbertChart K D E L R hn hm h
  let h₁ := IsPullback.of_hasPullback c (orderedUnionTripleInclusion K hn hm h)
  let h₂ := isospectralTripleHilbertChart_isPullback K D E L R hn hm h
  let H := (h₁.flip.paste_vert h₂.flip).flip
  change ((orderedUnionTripleChartSpecIso K hn hm h c).inv ≫ H.isoPullback.hom) ≫
    pullback.fst _ _ = _
  rw [Category.assoc, H.isoPullback_hom_fst]
  change (orderedUnionTripleChartSpecIso K hn hm h c).inv ≫
    pullback.fst c (orderedUnionTripleInclusion K hn hm h) ≫ affineTensorToBase R (A ⊗[R] B) C = _
  rw [← Category.assoc, orderedUnionTripleChartSpecIso_inv_fst]

local instance orderedInputRingCommRing : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

private def orderedInputRingEvalOverK :
    OrderedCoordinateRing K (n + m) →+* A ⊗[R] B :=
  (orderedChartInputEval K D E R).toRingHom.comp (MvPolynomial.map (algebraMap K R))

set_option backward.isDefEq.respectTransparency.types false in
private theorem affineOrderedInputPair_toLabels :
    affineOrderedInputPair K D E R hn hm ≫ isospectralPairAppend K hn hm =
      Spec.map (CommRingCat.ofHom (orderedInputRingEvalOverK K D E R)) := by
  let e := orderedAppendIso K n m
  let : IsIso (orderedBlockSplitMap K n m) := inferInstanceAs (IsIso e.inv)
  apply (cancel_mono (orderedBlockSplitMap K n m)).mp
  apply pullback.hom_ext
  · simp only [isospectralPairAppend, Category.assoc, orderedBlockSplitMap_fst,
      orderedAppendMap_comp_orderedFirstBlockMap, isospectralPairToOrderedPoints_fst,
      affineOrderedInputPair_fst_assoc, affineTensorFst]
    simp only [hilbertChartPoint, Spec.algebraMap]
    rw [isospectralChartFiberCoordinateIso_inv_toOrderedPoints K D R hn]
    let renameFirst := MvPolynomial.rename (R := K)
      (fun i : OrderedLabel.{u} n × Bool ↦ ((⟨Fin.castAdd m i.1.down⟩ : OrderedLabel.{u} (n + m)), i.2))
    change Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] B))) ≫
      Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K D R)) =
      Spec.map (CommRingCat.ofHom (orderedInputRingEvalOverK K D E R)) ≫
        Spec.map (CommRingCat.ofHom renameFirst.toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun k : OrderedCoordinateRing K n →+* A ⊗[R] B ↦ Spec.map (CommRingCat.ofHom k))
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [orderedInputRingEvalOverK, renameFirst]
    · rintro ⟨i, j⟩
      cases j <;> simp [orderedInputRingEvalOverK, renameFirst, orderedChartInputEval,
        orderedPointEval, orderedAppend_castAdd]
  · simp only [isospectralPairAppend, Category.assoc, orderedBlockSplitMap_snd,
      orderedAppendMap_comp_orderedSecondBlockMap, isospectralPairToOrderedPoints_snd,
      affineOrderedInputPair_snd_assoc, affineTensorSnd]
    simp only [hilbertChartPoint, Spec.algebraMap]
    rw [isospectralChartFiberCoordinateIso_inv_toOrderedPoints K E R hm]
    let f : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
    let renameSecond := MvPolynomial.rename (R := K)
      (fun i : OrderedLabel.{u} m × Bool ↦ ((⟨Fin.natAdd n i.1.down⟩ : OrderedLabel.{u} (n + m)), i.2))
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K E R)) =
      Spec.map (CommRingCat.ofHom (orderedInputRingEvalOverK K D E R)) ≫
        Spec.map (CommRingCat.ofHom renameSecond.toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun k : OrderedCoordinateRing K m →+* A ⊗[R] B ↦ Spec.map (CommRingCat.ofHom k))
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [f, orderedInputRingEvalOverK, renameSecond]
      change f (algebraMap R B (algebraMap K R z)) = algebraMap R (A ⊗[R] B) (algebraMap K R z)
      exact f.commutes _
    · rintro ⟨i, j⟩
      cases j <;> simp [f, orderedInputRingEvalOverK, renameSecond, orderedChartInputEval,
        orderedPointEval, orderedAppend_natAdd]

local notation "U" => A ⊗[R] B
local notation "T" => affineTensorRing R (A ⊗[R] B) C
local notation "c" => isospectralTripleHilbertChart K D E L R hn hm h

set_option backward.isDefEq.respectTransparency false in
private theorem orderedUnionTripleHilbertChart_label_evaluate (i : OrderedLabel.{u} (n + m) × Bool) :
    let := affineTensorAlgebra R U C
    (Spec.preimage (c ≫ pullback.fst pairBase (isospectralToBase K h) ≫
      isospectralPairAppend K hn hm)).hom (X i) =
        affineTensorLeftAlg R U C (orderedChartInputEval K D E R (X i)) ∧
    (Spec.preimage (c ≫ pullback.snd pairBase (isospectralToBase K h) ≫
      isospectralToOrderedPoints K h)).hom (X i) =
        affineTensorRightAlg R U C (orderedChartFiberEval K L R (X i)) := by
  let : Algebra R T := affineTensorAlgebra R U C
  let aL := affineTensorLeftAlg R U C
  let aR := affineTensorRightAlg R U C
  let lin := (aL).comp (orderedChartInputEval K D E R)
  let rin := (aR).comp (orderedChartFiberEval K L R)
  let leftK := aL.toRingHom.comp (orderedInputRingEvalOverK K D E R)
  let rightK := aR.toRingHom.comp (orderedChartFiberProjectionRingHom K L R)
  have hl : c ≫ pullback.fst pairBase (isospectralToBase K h) ≫ isospectralPairAppend K hn hm =
      Spec.map (CommRingCat.ofHom leftK) := by
    rw [isospectralTripleHilbertChart_fst_assoc, affineOrderedInputPair_toLabels,
      affineTensorFst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hr : c ≫ pullback.snd pairBase (isospectralToBase K h) ≫ isospectralToOrderedPoints K h =
      Spec.map (CommRingCat.ofHom rightK) := by
    rw [isospectralTripleHilbertChart_snd_assoc]
    unfold affineTensorSnd hilbertChartPoint
    simp only [Spec.algebraMap]
    rw [isospectralChartFiberCoordinateIso_inv_toOrderedPoints K L R h,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hleft : (Spec.preimage (c ≫ pullback.fst pairBase (isospectralToBase K h) ≫
        isospectralPairAppend K hn hm)).hom =
      leftK := by
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((Spec.map_preimage _).trans hl))
  have hright : (Spec.preimage (c ≫ pullback.snd pairBase (isospectralToBase K h) ≫
        isospectralToOrderedPoints K h)).hom =
      rightK := by
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((Spec.map_preimage _).trans hr))
  have hL : leftK (MvPolynomial.X i) = lin (MvPolynomial.X i) := by
    change aL (orderedChartInputEval K D E R (MvPolynomial.map (algebraMap K R) (MvPolynomial.X i))) =
      aL (orderedChartInputEval K D E R (MvPolynomial.X i))
    rw [MvPolynomial.map_X]
  have hR : rightK (MvPolynomial.X i) = rin (MvPolynomial.X i) := by
    change aR (orderedChartFiberProjectionRingHom K L R (MvPolynomial.X i)) =
      aR (orderedChartFiberEval K L R (MvPolynomial.X i))
    simp [orderedChartFiberEval]
  exact ⟨(DFunLike.congr_fun hleft (X i)).trans hL,
    (DFunLike.congr_fun hright (X i)).trans hR⟩

/-- Every actual ordered chart equation is the difference of the two
ordered-coordinate evaluations with the indicated label and axis. -/
theorem orderedUnionTripleHilbertChart_equation (i : Fin (2 * (n + m))) :
    let := affineTensorAlgebra R U C
    let x : OrderedCoordinateRing R (n + m) := X ((orderedLabelCoordinateEquivFin (n + m)).symm i)
    orderedUnionTripleChartEquation K hn hm h c i =
      (orderedChartInputEval K D E R x ⊗ₜ[R] (1 : C)) -
        ((1 : U) ⊗ₜ[R] orderedChartFiberEval K L R x) := by
  let label := (orderedLabelCoordinateEquivFin (n + m)).symm i
  obtain ⟨hLeft, hRight⟩ :=
    orderedUnionTripleHilbertChart_label_evaluate K D E L R hn hm h label
  exact congrArg₂ Sub.sub hLeft hRight

set_option backward.isDefEq.respectTransparency false in
private theorem orderedUnionTripleHilbertChart_ideal_eq_matching :
    orderedUnionTripleChartIdeal K hn hm h c =
      (tensorMatchingDifferenceIdeal (orderedChartInputEval K D E R)
        (orderedChartFiberEval K L R) : Ideal T) := by
  let : Algebra R T := affineTensorAlgebra R U C
  let aL := affineTensorLeftAlg R U C
  let aR := affineTensorRightAlg R U C
  let lin := (aL).comp (orderedChartInputEval K D E R)
  let rin := (aR).comp (orderedChartFiberEval K L R)
  have hC : lin.toRingHom.comp MvPolynomial.C = rin.toRingHom.comp MvPolynomial.C := by
    ext r
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← MvPolynomial.algebraMap_eq] using (lin.commutes r).trans (rin.commutes r).symm
  have hDiff : polynomialDifferenceIdeal lin.toRingHom rin.toRingHom =
      (tensorMatchingDifferenceIdeal (orderedChartInputEval K D E R)
        (orderedChartFiberEval K L R) : Ideal T) :=
    polynomialDifferenceIdeal_eq_full _ _ hC
  rw [← hDiff, orderedUnionTripleChartIdeal, polynomialDifferenceIdeal, polynomialDifferenceIdeal]
  congr 1
  apply congrArg Set.range
  funext i
  obtain ⟨hLeft, hRight⟩ :=
    orderedUnionTripleHilbertChart_label_evaluate K D E L R hn hm h i
  exact congrArg₂ Sub.sub hLeft hRight

/-- The quotient of the actual ordered triple chart by its coordinate
differences is the ordered input algebra modulo the matching ideal. -/
def orderedUnionTripleHilbertChartQuotientEquiv :
    let := affineTensorAlgebra R U C
    (T ⧸ orderedUnionTripleChartIdeal K hn hm h c) ≃ₐ[R]
      (U ⧸ orderedChartMatchingIdeal K D E L R) := by
  let := affineTensorAlgebra R U C
  let e := Ideal.quotientEquivAlgOfEq R (orderedUnionTripleHilbertChart_ideal_eq_matching K D E L R hn hm h)
  exact e.trans (tensorMatchingQuotientEquiv (orderedChartInputEval K D E R)
    (orderedChartFiberEval K L R) (orderedChartFiberEval_surjective K L R))

/-- The comparison with the ordered input quotient is the identity on the
ordered input factors. -/
@[simp]
theorem orderedUnionTripleHilbertChartQuotientEquiv_symm_input (u : U) :
    (orderedUnionTripleHilbertChartQuotientEquiv K D E L R hn hm h).symm
        (Ideal.Quotient.mk (orderedChartMatchingIdeal K D E L R) u) =
      Ideal.Quotient.mk (orderedUnionTripleChartIdeal K hn hm h c) (u ⊗ₜ[R] (1 : C)) :=
  rfl

private abbrev affineIdealQuotient (Q : Type u) [CommRing Q] (J : Ideal Q) : CommRingCat.{u} :=
  CommRingCat.of (Q ⧸ J)

private def affineIdealQuotientToBase (Q V : Type u) [CommRing Q] [CommRing V] [Algebra Q V]
    (J : Ideal V) : Spec (affineIdealQuotient V J) ⟶ Spec (CommRingCat.of Q) :=
  Spec.algebraMap Q (V ⧸ J)

private theorem affineTensorChartQuotientToBase_eq (Q V W : Type u)
    [CommRing Q] [CommRing V] [CommRing W] [Algebra Q V] [Algebra Q W]
    (J : Ideal (affineTensorRing Q V W)) :
    let _ := affineTensorAlgebra Q V W
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ affineTensorToBase Q V W =
      affineIdealQuotientToBase Q (affineTensorRing Q V W) J := by
  let : Algebra Q (affineTensorRing Q V W) := affineTensorAlgebra Q V W
  exact spec_algebraMap_comp Q (affineTensorRing Q V W) ((affineTensorRing Q V W) ⧸ J)

set_option backward.isDefEq.respectTransparency false in
private def affineMatchingComparisonIso {Q P V W : Type u}
    [CommRing Q] [CommRing P] [CommRing V] [CommRing W]
    [Algebra Q P] [Algebra Q V] [Algebra Q W]
    (a : P →ₐ[Q] V) (b : P →ₐ[Q] W) (hb : Function.Surjective b)
    (J : Ideal (affineTensorRing Q V W))
    (hJ : J = (tensorMatchingDifferenceIdeal a b : Ideal (affineTensorRing Q V W))) :
    Spec (affineIdealQuotient (affineTensorRing Q V W) J) ≅
      Spec (affineIdealQuotient V (Ideal.map a.toRingHom (RingHom.ker b.toRingHom))) := by
  subst J
  exact Scheme.Spec.mapIso (tensorMatchingQuotientEquiv a b hb).symm.toRingEquiv.toCommRingCatIso.op

set_option backward.isDefEq.respectTransparency false in
private theorem affineMatchingComparisonIso_inv_toBase {Q P V W : Type u}
    [CommRing Q] [CommRing P] [CommRing V] [CommRing W]
    [Algebra Q P] [Algebra Q V] [Algebra Q W]
    (a : P →ₐ[Q] V) (b : P →ₐ[Q] W) (hb : Function.Surjective b)
    (J : Ideal (affineTensorRing Q V W))
    (hJ : J = (tensorMatchingDifferenceIdeal a b : Ideal (affineTensorRing Q V W))) :
    let _ := affineTensorAlgebra Q V W
    (affineMatchingComparisonIso a b hb J hJ).inv ≫
        affineIdealQuotientToBase Q (affineTensorRing Q V W) J =
      affineIdealQuotientToBase Q V (Ideal.map a.toRingHom (RingHom.ker b.toRingHom)) := by
  subst J
  exact spec_algHom_comp_algebraMap (tensorMatchingQuotientEquiv a b hb).toAlgHom

set_option backward.isDefEq.respectTransparency.types false in
/-- The actual ordered fibre product over an affine Hilbert-chart triple is
the spectrum of the input algebra modulo the actual output matching ideal. -/
def orderedUnionTripleOverHilbertChartMatchingSpecIso :
    pullback (hilbertChartTriple K D E L R hn hm h) (orderedUnionTripleToAmbient K hn hm h) ≅
      Spec (affineIdealQuotient (A ⊗[R] B) (orderedChartMatchingIdeal K D E L R)) := by
  let J := orderedUnionTripleChartIdeal K hn hm h c
  let hJ := orderedUnionTripleHilbertChart_ideal_eq_matching K D E L R hn hm h
  exact orderedUnionTripleOverHilbertChartSpecIso K D E L R hn hm h ≪≫
    affineMatchingComparisonIso (orderedChartInputEval K D E R) (orderedChartFiberEval K L R)
      (orderedChartFiberEval_surjective K L R) J hJ

set_option backward.isDefEq.respectTransparency.types false in
/-- The matching-quotient comparison intertwines the actual finite
projection to the Hilbert chart with the scalar map of its algebra. -/
@[reassoc]
theorem orderedUnionTripleOverHilbertChartMatchingSpecIso_inv_fst :
    (orderedUnionTripleOverHilbertChartMatchingSpecIso K D E L R hn hm h).inv ≫
      pullback.fst (hilbertChartTriple K D E L R hn hm h) (orderedUnionTripleToAmbient K hn hm h) =
      affineIdealQuotientToBase R U (orderedChartMatchingIdeal K D E L R) := by
  rw [orderedUnionTripleOverHilbertChartMatchingSpecIso, Iso.trans_inv, Category.assoc,
    orderedUnionTripleOverHilbertChartSpecIso_inv_fst, affineTensorChartQuotientToBase_eq]
  exact affineMatchingComparisonIso_inv_toBase (orderedChartInputEval K D E R)
    (orderedChartFiberEval K L R) (orderedChartFiberEval_surjective K L R) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem affineMatchingComparisonIso_inv_input {Q P V W : Type u}
    [CommRing Q] [CommRing P] [CommRing V] [CommRing W]
    [Algebra Q P] [Algebra Q V] [Algebra Q W]
    (a : P →ₐ[Q] V) (b : P →ₐ[Q] W) (hb : Function.Surjective b)
    (J : Ideal (affineTensorRing Q V W))
    (hJ : J = (tensorMatchingDifferenceIdeal a b : Ideal (affineTensorRing Q V W))) :
    (affineMatchingComparisonIso a b hb J hJ).inv ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ affineTensorFst Q V W =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.map a.toRingHom (RingHom.ker b.toRingHom)))) := by
  subst J
  let e := tensorMatchingQuotientEquiv a b hb
  change Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (tensorMatchingDifferenceIdeal a b))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap V (V ⊗[Q] W))) = _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro v
  change e (Ideal.Quotient.mk (tensorMatchingDifferenceIdeal a b) (v ⊗ₜ[Q] (1 : W))) = _
  apply e.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem orderedUnionTripleOverHilbertChartSpecIso_inv_snd_toInput :
    (orderedUnionTripleOverHilbertChartSpecIso K D E L R hn hm h).inv ≫
      pullback.snd (hilbertChartTriple K D E L R hn hm h) (orderedUnionTripleToAmbient K hn hm h) ≫
        orderedUnionTripleToInput K hn hm h =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (orderedUnionTripleChartIdeal K hn hm h c))) ≫
        affineTensorFst R U C ≫ affineOrderedInputPair K D E R hn hm := by
  let c' := isospectralTripleHilbertChart K D E L R hn hm h
  let h₁ := IsPullback.of_hasPullback c' (orderedUnionTripleInclusion K hn hm h)
  let h₂ := isospectralTripleHilbertChart_isPullback K D E L R hn hm h
  let H := (h₁.flip.paste_vert h₂.flip).flip
  change ((orderedUnionTripleChartSpecIso K hn hm h c').inv ≫ H.isoPullback.hom) ≫
    pullback.snd _ _ ≫ orderedUnionTripleToInput K hn hm h = _
  rw [Category.assoc, H.isoPullback_hom_snd_assoc]
  have hInput : orderedUnionTripleToInput K hn hm h = orderedUnionTripleInclusion K hn hm h ≫
      pullback.fst pairBase (isospectralToBase K h) := by
    exact pullback.lift_fst _ _ _
  have hc : c' ≫ pullback.fst pairBase (isospectralToBase K h) =
      affineTensorFst R U C ≫ affineOrderedInputPair K D E R hn hm :=
    isospectralTripleHilbertChart_fst K D E L R hn hm h
  rw [hInput, ← pullback.condition_assoc, hc, ← Category.assoc, orderedUnionTripleChartSpecIso_inv_fst]

set_option backward.isDefEq.respectTransparency false in
/-- The affine matching quotient maps to the ordered input fibre by the
actual quotient of the ordered input tensor algebra. -/
@[reassoc]
theorem orderedUnionTripleOverHilbertChartMatchingSpecIso_inv_snd_toInput :
    (orderedUnionTripleOverHilbertChartMatchingSpecIso K D E L R hn hm h).inv ≫
      pullback.snd (hilbertChartTriple K D E L R hn hm h) (orderedUnionTripleToAmbient K hn hm h) ≫
        orderedUnionTripleToInput K hn hm h =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (orderedChartMatchingIdeal K D E L R))) ≫
        affineOrderedInputPair K D E R hn hm := by
  let J := orderedUnionTripleChartIdeal K hn hm h c
  let hJ := orderedUnionTripleHilbertChart_ideal_eq_matching K D E L R hn hm h
  let e := affineMatchingComparisonIso (orderedChartInputEval K D E R) (orderedChartFiberEval K L R)
    (orderedChartFiberEval_surjective K L R) J hJ
  change (e.inv ≫ (orderedUnionTripleOverHilbertChartSpecIso K D E L R hn hm h).inv) ≫ _ = _
  rw [Category.assoc, orderedUnionTripleOverHilbertChartSpecIso_inv_snd_toInput]
  have hr : e.inv ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ affineTensorFst R U C =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (orderedChartMatchingIdeal K D E L R))) :=
    affineMatchingComparisonIso_inv_input (orderedChartInputEval K D E R) (orderedChartFiberEval K L R)
      (orderedChartFiberEval_surjective K L R) J hJ
  change e.inv ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫
    affineTensorFst R U C ≫ affineOrderedInputPair K D E R hn hm = _
  simpa only [Category.assoc] using congrArg (· ≫ affineOrderedInputPair K D E R hn hm) hr

end

end QtSelection.Geometry.MonomialChart.Atlas
