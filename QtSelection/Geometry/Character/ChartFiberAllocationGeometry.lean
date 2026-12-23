import QtSelection.Geometry.Character.ChartFiberCanonicalBlockMap
import QtSelection.Geometry.Character.ChartFiberAllocationProduct
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FixedFiberAllocations

/-!
# Actual allocation covers on ordered chart spectra

The geometrically defined selector opens are exactly the images of the
affine allocation maps. The cover, pairwise disjointness, and relabelling
law therefore transfer to the actual chart ring.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra ℚ K]

section Naturality

variable {r : ℕ} (hr : 0 < r) (J : FerrersIndex.{u} r)
variable [Algebra (CoordinateRing K (ferrersWords J)) K]
variable (P : AffineFamily PlaneVar K r)
variable (hJ : Spec.algebraMap (CoordinateRing K (ferrersWords J)) K ≫ ferrersChartInclusion K hr J =
  familyToFerrers (S := K) hr P)

local notation "Chart" => CoordinateRing K (ferrersWords J)
local notation "C" => orderedChartFiberRing K J K

omit [IsAlgClosed K] [Algebra ℚ K] in
include hJ in
private theorem isScalarTower_of_chartFamilyPoint : IsScalarTower K Chart K := by
  have he := congrArg (· ≫ ferrersToBase K hr) hJ
  rw [Category.assoc, chartInGlued_comp_gluedToBase K ferrersWords (ferrersWords_hasOne hr) J,
    familyToFerrers_over_base] at he
  change Spec.map (CommRingCat.ofHom (algebraMap Chart K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Chart)) =
    Spec.map (CommRingCat.ofHom (algebraMap K K)) at he
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at he
  exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (Spec.map_injective he)).symm

/-- The chart-to-family fibre comparison retains the complete label action. -/
@[reassoc]
theorem chartFiberIsoFamilyFiber_relabel (σ : Equiv.Perm (OrderedLabel.{u} r)) :
    Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel K J K σ).toRingHom) ≫
      (chartFiberIsoFamilyFiber K hr J P hJ).hom =
    (chartFiberIsoFamilyFiber K hr J P hJ).hom ≫ isospectralFamilyFiberRelabelMap K hr P σ := by
  let : IsScalarTower K Chart K := isScalarTower_of_chartFamilyPoint K hr J P hJ
  let e := pullback.congrHom hJ (rfl : isospectralToHilbert K hr = isospectralToHilbert K hr)
  have he : isospectralChartFiberRelabelMap K hr J K σ ≫ e.hom =
      e.hom ≫ isospectralFamilyFiberRelabelMap K hr P σ := by
    apply pullback.hom_ext
    · simp only [e, pullback.congrHom_hom, pullback.map, Category.assoc,
        isospectralChartFiberRelabelMap, isospectralFamilyFiberRelabelMap,
        pullback.lift_fst, Category.comp_id]
    · simp only [e, pullback.congrHom_hom, pullback.map, Category.assoc,
        isospectralChartFiberRelabelMap, isospectralFamilyFiberRelabelMap,
        pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]
  simp only [chartFiberIsoFamilyFiber, Iso.trans_hom, Iso.symm_hom]
  change Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel K J K σ).toRingHom) ≫
      (isospectralChartFiberCoordinateIso K J K hr).inv ≫ e.hom =
      ((isospectralChartFiberCoordinateIso K J K hr).inv ≫ e.hom) ≫ isospectralFamilyFiberRelabelMap K hr P σ
  rw [← Category.assoc, isospectralChartFiberCoordinateIso_relabel K hr J K σ, Category.assoc, he,
    Category.assoc]

end Naturality

variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal)
variable (a b : Plane (R := K)) (ha : a ∈ F.ideal) (hb : b ∈ G.ideal) (hab : a + b = 1)
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (J : FerrersIndex.{u} (n + m))
variable [Algebra (CoordinateRing K (ferrersWords D)) K] [Algebra (CoordinateRing K (ferrersWords E)) K]
  [Algebra (CoordinateRing K (ferrersWords J)) K]
variable (hD : Spec.algebraMap (CoordinateRing K (ferrersWords D)) K ≫ ferrersChartInclusion K hn D =
      familyToFerrers (S := K) hn F)
    (hE : Spec.algebraMap (CoordinateRing K (ferrersWords E)) K ≫ ferrersChartInclusion K hm E =
      familyToFerrers (S := K) hm G)
    (hJ : Spec.algebraMap (CoordinateRing K (ferrersWords J)) K ≫ ferrersChartInclusion K h J =
      familyToFerrers (S := K) h (F.disjointUnion G hC))

private abbrev labelsAt (_ : Type u) (n m : ℕ) := OrderedLabel.{u} (n + m)

local notation "Labels" => labelsAt K n m
local notation "I" => LabelAllocation Labels n
local notation "P" => F.disjointUnion G hC
local notation "A" => orderedChartFiberRing K D K
local notation "B" => orderedChartFiberRing K E K
local notation "C" => orderedChartFiberRing K J K
local notation "T" => A ⊗[K] B
local notation "U" => isospectralUnionFiberSelectorOpen K h F G hC a b
local notation "outIso" => chartFiberIsoFamilyFiber K h J P hJ
local notation "inIso" => isospectralFixedUnionFiberBlockChartTensorIso K hn hm h F G hC ha hb hab D E hD hE
local notation "f₀" => chartFiberCanonicalBlockHom K hn hm h F G hC a b ha hb hab D E J hD hE hJ
local notation "falloc" => orderedChartFiberAllocationHom K K D E J f₀
local notation "allocRange" => orderedChartFiberAllocationRange K K D E J f₀
local notation "actualOpen" => isospectralUnionFiberAllocationOpen K h F G hC a b

private theorem chartAllocationSpecMap_comp_relabel (s : I) :
    Spec.map (CommRingCat.ofHom (R := C) (S := T) (falloc s).toRingHom) ≫ (outIso).hom ≫
      isospectralFamilyFiberRelabelMap K h P (orderedLabelConsecutiveToAllocation s) =
    (inIso).hom ≫ (U).ι := by
  let σ := orderedLabelConsecutiveToAllocation s
  have hf : Spec.map (CommRingCat.ofHom (R := C) (S := T) (falloc s).toRingHom) =
      Spec.map (CommRingCat.ofHom (f₀).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel K J K σ.symm).toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  rw [hf, Category.assoc, chartFiberIsoFamilyFiber_relabel_assoc K h J P hJ σ.symm]
  have he : isospectralFamilyFiberRelabelMap K h P σ.symm ≫ isospectralFamilyFiberRelabelMap K h P σ =
      𝟙 (isospectralFamilyFiber K h P) :=
    (isospectralFamilyFiberRelabelIso K h P σ).inv_hom_id
  rw [he, Category.comp_id, chartFiberCanonicalBlockHom_Spec]
  simp only [chartFiberCanonicalBlockSpecMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The affine allocation range is exactly the selected geometric open. -/
theorem mem_orderedChartFiberAllocationRange_iff_mem_actualOpen (s : I) (p : PrimeSpectrum C) :
    p ∈ allocRange s ↔ (outIso).hom p ∈ actualOpen s := by
  let σ := orderedLabelConsecutiveToAllocation s
  let f := Spec.map (CommRingCat.ofHom (R := C) (S := T) (falloc s).toRingHom)
  let k := (outIso).hom ≫ isospectralFamilyFiberRelabelMap K h P σ
  have hk : Function.Injective k :=
    ((isospectralFamilyFiberRelabelIso K h P σ).hom.homeomorph.injective).comp (outIso).hom.homeomorph.injective
  have hfk : f ≫ k = (inIso).hom ≫ (U).ι := chartAllocationSpecMap_comp_relabel K hn hm h F G hC a b ha hb hab
    D E J hD hE hJ s
  change p ∈ Set.range f ↔ k p ∈ U
  constructor
  · rintro ⟨q, rfl⟩
    change (f ≫ k) q ∈ U
    rw [hfk, Scheme.Hom.comp_apply]
    exact ((inIso).hom q).property
  · intro hp
    let y : (U : Scheme) := ⟨k p, hp⟩
    refine ⟨(inIso).inv y, hk ?_⟩
    change (f ≫ k) ((inIso).inv y) = k p
    rw [hfk, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
    rfl

/-- The actual allocation restrictions cover the prime spectrum of the total chart fibre. -/
theorem orderedChartFiberCanonicalAllocationRange_cover (p : PrimeSpectrum C) :
    ∃ s : I, p ∈ allocRange s := by
  obtain ⟨s, hs⟩ := isospectralUnionFiberAllocationOpen_cover K hn hm h F G hC a b ha hb hab ((outIso).hom p)
  exact ⟨s, (mem_orderedChartFiberAllocationRange_iff_mem_actualOpen K hn hm h F G hC a b ha hb hab
    D E J hD hE hJ s p).mpr hs⟩

/-- Distinct allocations have disjoint affine images. -/
theorem orderedChartFiberCanonicalAllocationRange_pairwise_disjoint :
    Pairwise (fun s t : I ↦ Disjoint (allocRange s) (allocRange t)) := by
  intro s t hst
  have hd := isospectralUnionFiberAllocationOpen_pairwise_disjoint K h F G hC a b ha hb hab hst
  change Disjoint (actualOpen s) (actualOpen t) at hd
  rw [← TopologicalSpace.Opens.coe_disjoint] at hd
  apply Set.disjoint_left.mpr
  intro p hs ht
  let hm := mem_orderedChartFiberAllocationRange_iff_mem_actualOpen K hn hm h F G hC a b ha hb hab D E J hD hE hJ
  exact Set.disjoint_left.mp hd ((hm s p).mp hs) ((hm t p).mp ht)

/-- The full actual ordered chart fibre is the product of one tensor-fibre
algebra for each allocation of the labels of the two fixed blocks. -/
def orderedChartFiberCanonicalAllocationProduct : C ≃ₐ[K] (I → T) :=
  orderedChartFiberAllocationProduct K K D E J f₀ h
    (chartFiberCanonicalBlockHom_isOpenImmersion K hn hm h F G hC a b ha hb hab D E J hD hE hJ)
    (orderedChartFiberCanonicalAllocationRange_pairwise_disjoint K hn hm h F G hC a b ha hb hab D E J hD hE hJ)
    (orderedChartFiberCanonicalAllocationRange_cover K hn hm h F G hC a b ha hb hab D E J hD hE hJ)

@[simp]
theorem orderedChartFiberCanonicalAllocationProduct_apply (x : C) (s : I) :
    orderedChartFiberCanonicalAllocationProduct K hn hm h F G hC a b ha hb hab D E J hD hE hJ x s =
      falloc s x := rfl

end QtSelection.Geometry.Character
