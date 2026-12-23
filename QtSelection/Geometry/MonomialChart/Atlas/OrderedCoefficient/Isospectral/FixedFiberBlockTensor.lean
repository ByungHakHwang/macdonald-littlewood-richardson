import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FixedFiberBlockIso
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinates

/-!
# The affine tensor presentation of a fixed two-block fibre
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart Representable Algebra.TensorProduct

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra ℚ K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal)
variable {a b : Plane (R := K)} (ha : a ∈ F.ideal) (hb : b ∈ G.ideal) (hab : a + b = 1)

/-- Affine presentations of the two actual input fibres give the tensor
presentation of the prescribed-allocation open of the actual union fibre. -/
def isospectralFixedUnionFiberBlockSpecIso (A B : Type u) [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    (eA : Spec (CommRingCat.of A) ≅ isospectralFamilyFiber K hn F)
    (eB : Spec (CommRingCat.of B) ≅ isospectralFamilyFiber K hm G)
    (hA : eA.hom ≫ isospectralFamilyFiberToField K hn F = Spec.algebraMap K A)
    (hB : eB.hom ≫ isospectralFamilyFiberToField K hm G = Spec.algebraMap K B) :
    Spec (CommRingCat.of (A ⊗[K] B)) ≅
      (isospectralUnionFiberSelectorOpen K h F G hC a b : Scheme) :=
  (pullbackSpecIso K A B).symm ≪≫ asIso (pullback.map _ _ _ _ eA.hom eB.hom (𝟙 _)
    ((Category.comp_id _).trans hA.symm) ((Category.comp_id _).trans hB.symm)) ≪≫
    isospectralFixedUnionFiberBlockIso K hn hm h F G hC ha hb hab

section AffinePresentations

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable (eA : Spec (CommRingCat.of A) ≅ isospectralFamilyFiber K hn F)
  (eB : Spec (CommRingCat.of B) ≅ isospectralFamilyFiber K hm G)
variable (hA : eA.hom ≫ isospectralFamilyFiberToField K hn F = Spec.algebraMap K A)
  (hB : eB.hom ≫ isospectralFamilyFiberToField K hm G = Spec.algebraMap K B)

local notation "Z" => isospectralUnionFiberSelectorOpen K h F G hC a b
local notation "iso" => isospectralFixedUnionFiberBlockSpecIso K hn hm h F G hC ha hb hab A B eA eB hA hB

@[reassoc]
theorem isospectralFixedUnionFiberBlockSpecIso_toFirstOrdered :
    (iso).hom ≫ (Z).ι ≫ isospectralFamilyFiberToOrderedPoints K h (F.disjointUnion G hC) ≫
      orderedFirstBlockMap K n m = Spec.map (CommRingCat.ofHom includeLeftRingHom) ≫
        eA.hom ≫ isospectralFamilyFiberToOrderedPoints K hn F := by
  have hProj := isospectralFixedUnionFiberBlockIso_toFirstOrdered K hn hm h F G hC ha hb hab
  simp only [isospectralFamilyFiberToOrderedPoints, Category.assoc] at hProj
  simp only [isospectralFixedUnionFiberBlockSpecIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    hProj, pullback.map, pullback.lift_fst_assoc,
    pullbackSpecIso_inv_fst_assoc]

@[reassoc]
theorem isospectralFixedUnionFiberBlockSpecIso_toSecondOrdered :
    (iso).hom ≫ (Z).ι ≫ isospectralFamilyFiberToOrderedPoints K h (F.disjointUnion G hC) ≫
      orderedSecondBlockMap K n m = Spec.map (CommRingCat.ofHom (includeRight (R := K) (A := A)).toRingHom) ≫
        eB.hom ≫ isospectralFamilyFiberToOrderedPoints K hm G := by
  have hProj := isospectralFixedUnionFiberBlockIso_toSecondOrdered K hn hm h F G hC ha hb hab
  simp only [isospectralFamilyFiberToOrderedPoints, Category.assoc] at hProj
  simp only [isospectralFixedUnionFiberBlockSpecIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    hProj, pullback.map, pullback.lift_snd_assoc,
    pullbackSpecIso_inv_snd_assoc, isospectralFamilyFiberToOrderedPoints, Category.assoc]
  rfl

@[reassoc]
theorem isospectralFixedUnionFiberBlockSpecIso_toField :
    (iso).hom ≫ (Z).ι ≫ isospectralFamilyFiberToField K h (F.disjointUnion G hC) =
      Spec.algebraMap K (A ⊗[K] B) := by
  simp only [isospectralFixedUnionFiberBlockSpecIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    isospectralFixedUnionFiberBlockIso_toField, pullback.map, pullback.lift_fst_assoc,
    pullbackSpecIso_inv_fst_assoc, hA]
  change Spec.map (CommRingCat.ofHom (includeLeftRingHom (R := K) (A := A) (B := B))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K A)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

end AffinePresentations

variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
variable [Algebra (CoordinateRing K (ferrersWords D)) K]
  [Algebra (CoordinateRing K (ferrersWords E)) K]

/-- In Ferrers coordinates the canonical block fibre is the spectrum of the
tensor product of the two actual ordered chart-fibre algebras. -/
def isospectralFixedUnionFiberBlockChartTensorIso
    (hD : Spec.algebraMap (CoordinateRing K (ferrersWords D)) K ≫ ferrersChartInclusion K hn D =
      familyToFerrers (S := K) hn F)
    (hE : Spec.algebraMap (CoordinateRing K (ferrersWords E)) K ≫ ferrersChartInclusion K hm E =
      familyToFerrers (S := K) hm G) :
    Spec (CommRingCat.of (orderedChartFiberRing K D K ⊗[K] orderedChartFiberRing K E K)) ≅
      (isospectralUnionFiberSelectorOpen K h F G hC a b : Scheme) := by
  let eD := (isospectralChartFiberCoordinateIso K D K hn).symm ≪≫ pullback.congrHom hD rfl
  let eE := (isospectralChartFiberCoordinateIso K E K hm).symm ≪≫ pullback.congrHom hE rfl
  refine isospectralFixedUnionFiberBlockSpecIso K hn hm h F G hC ha hb hab _ _ eD eE ?_ ?_
  · simp only [eD, Iso.trans_hom, Iso.symm_hom, Category.assoc, isospectralFamilyFiberToField,
      pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id, isospectralChartFiberCoordinateIso_inv_fst]
  · simp only [eE, Iso.trans_hom, Iso.symm_hom, Category.assoc, isospectralFamilyFiberToField,
      pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id, isospectralChartFiberCoordinateIso_inv_fst]

section ChartProjections

variable (hD : Spec.algebraMap (CoordinateRing K (ferrersWords D)) K ≫ ferrersChartInclusion K hn D =
  familyToFerrers (S := K) hn F)
variable (hE : Spec.algebraMap (CoordinateRing K (ferrersWords E)) K ≫ ferrersChartInclusion K hm E =
  familyToFerrers (S := K) hm G)

local notation "e" => isospectralFixedUnionFiberBlockChartTensorIso K hn hm h F G hC ha hb hab D E hD hE
local notation "Z" => isospectralUnionFiberSelectorOpen K h F G hC a b
local notation "B₁" => orderedChartFiberRing K D K
local notation "B₂" => orderedChartFiberRing K E K

@[reassoc]
theorem isospectralFixedUnionFiberBlockChartTensorIso_toField :
    (e).hom ≫ (Z).ι ≫ isospectralFamilyFiberToField K h (F.disjointUnion G hC) =
      Spec.algebraMap K (B₁ ⊗[K] B₂) := by
  unfold isospectralFixedUnionFiberBlockChartTensorIso
  apply isospectralFixedUnionFiberBlockSpecIso_toField

@[reassoc]
theorem isospectralFixedUnionFiberBlockChartTensorIso_toFirstOrdered :
    (e).hom ≫ (Z).ι ≫ isospectralFamilyFiberToOrderedPoints K h (F.disjointUnion G hC) ≫
      orderedFirstBlockMap K n m = Spec.map (CommRingCat.ofHom (includeLeftRingHom (R := K) (A := B₁) (B := B₂))) ≫
        Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K D K)) := by
  unfold isospectralFixedUnionFiberBlockChartTensorIso
  rw [isospectralFixedUnionFiberBlockSpecIso_toFirstOrdered]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, isospectralFamilyFiberToOrderedPoints,
    pullback.congrHom_hom, pullback.map, pullback.lift_snd_assoc, Category.comp_id,
    isospectralChartFiberCoordinateIso_inv_toOrderedPoints]

@[reassoc]
theorem isospectralFixedUnionFiberBlockChartTensorIso_toSecondOrdered :
    (e).hom ≫ (Z).ι ≫ isospectralFamilyFiberToOrderedPoints K h (F.disjointUnion G hC) ≫
      orderedSecondBlockMap K n m =
        Spec.map (CommRingCat.ofHom (includeRight (R := K) (A := B₁) (B := B₂)).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K E K)) := by
  unfold isospectralFixedUnionFiberBlockChartTensorIso
  rw [isospectralFixedUnionFiberBlockSpecIso_toSecondOrdered]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, isospectralFamilyFiberToOrderedPoints,
    pullback.congrHom_hom, pullback.map, pullback.lift_snd_assoc, Category.comp_id,
    isospectralChartFiberCoordinateIso_inv_toOrderedPoints]

end ChartProjections

end QtSelection.Geometry.MonomialChart.Atlas
