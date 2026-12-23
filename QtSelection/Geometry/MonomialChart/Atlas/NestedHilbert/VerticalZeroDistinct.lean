import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZero
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedIncidenceField
import QtSelection.Geometry.ClosedGeometricLift

/-!
# Distinct configurations in the ordered nested axis-zero locus

Dropping the last label of a distinct configuration produces its nested
smaller family. The principal open of distinct horizontal coordinates
therefore maps into the vertical-coordinate-zero nested locus and detects
its dimension lower bound.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K]

private theorem orderedFirstBlock_distinct_le (n m : ℕ) :
    orderedDistinctOpen K (n + m) ≤ (orderedFirstBlockMap K n m) ⁻¹ᵁ orderedDistinctOpen K n := by
  let b (i : OrderedLabel.{u} n) : OrderedLabel.{u} (n + m) := ⟨Fin.castAdd m i.down⟩
  have binj : Function.Injective b := by
    intro i j h
    apply ULift.ext
    exact Fin.castAdd_injective n m (congrArg ULift.down h)
  intro x hx
  change orderedFirstBlockMap K n m x ∈ orderedDistinctOpen K n
  apply (mem_orderedDistinctOpen_iff K _).mpr
  intro i j hij
  have h (ε : Bool) :
      orderedCoordinateDifference K i j ε ∈ (orderedFirstBlockMap K n m x).asIdeal ↔
        orderedCoordinateDifference K (b i) (b j) ε ∈ x.asIdeal := by
    let f : OrderedCoordinateRing K n →ₐ[K] OrderedCoordinateRing K (n + m) :=
      MvPolynomial.rename (R := K) (fun p ↦ (b p.1, p.2))
    change f (orderedCoordinateDifference K i j ε) ∈ x.asIdeal ↔ _
    simp only [f, orderedCoordinateDifference, map_sub, MvPolynomial.rename_X]
  simp only [h]
  exact (mem_orderedDistinctOpen_iff K x).mp hx (b i) (b j) (fun he ↦ hij (binj he))

variable [Algebra ℚ K] (k : ℕ)

local notation "Y" => orderedNestedFirstScheme K k
local notation "V₁" => orderedDistinctOpen K (k + 1)
local notation "V₂" => orderedDistinctOpen K (k + 2)
local notation "h₁" => Nat.succ_pos k
local notation "h₂" => Nat.succ_pos (k + 1)
local notation "pr" => orderedFirstBlockMap K (k + 1) 1
local notation "g" => orderedNestedFirstToLarge K k
local notation "a" => orderedNestedFirstFullOrder K k
local notation "o₁" => isospectralToOrderedPoints K h₁
local notation "o₂" => isospectralToOrderedPoints K h₂
local notation "q₁" => isospectralToHilbert K h₁
local notation "q₂" => isospectralToHilbert K h₂
local notation "b₁" => isospectralToBase K h₁
local notation "b₂" => isospectralToBase K h₂

private def distinctPrefix : (V₂ : Scheme.{u}) ⟶ (V₁ : Scheme.{u}) :=
  (pr).resLE (V₁) (V₂) (orderedFirstBlock_distinct_le K (k + 1) 1)

omit [Algebra ℚ K] in
private theorem distinctPrefix_comp_ι :
    distinctPrefix K k ≫ (V₁).ι = (V₂).ι ≫ pr :=
  Scheme.Hom.resLE_comp_ι _ _

private def distinctIsospectralMap {n : ℕ} (hn : 0 < n) :
    (orderedDistinctOpen K n : Scheme.{u}) ⟶ isospectralHilbertScheme K hn :=
  (isospectralDistinctIso K hn).inv ≫ (isospectralDistinctOpen K hn).ι

private theorem distinctIsospectralMap_comp_ordered {n : ℕ} (hn : 0 < n) :
    distinctIsospectralMap K hn ≫ isospectralToOrderedPoints K hn = (orderedDistinctOpen K n).ι := by
  let e := isospectralDistinctIso K hn
  calc
    _ = e.inv ≫ (isospectralDistinctOpen K hn).ι ≫ isospectralToOrderedPoints K hn :=
      Category.assoc _ _ _
    _ = e.inv ≫ e.hom ≫ (orderedDistinctOpen K n).ι :=
      congrArg (e.inv ≫ ·) (isospectralDistinctToOrdered_comp_ι K hn).symm
    _ = _ := e.inv_hom_id_assoc _

local notation "t₁" => (distinctPrefix K k ≫ distinctIsospectralMap K h₁)
local notation "t₂" => distinctIsospectralMap K h₂

private theorem distinctSmall_comp_ordered : t₁ ≫ o₁ = (V₂).ι ≫ pr := by
  rw [Category.assoc, distinctIsospectralMap_comp_ordered, distinctPrefix_comp_ι]

private theorem distinctPair_base : t₁ ≫ b₁ = t₂ ≫ b₂ := by
  calc
    _ = (t₁ ≫ o₁) ≫ orderedPointToBase K (k + 1) :=
      (congrArg (t₁ ≫ ·) (isospectralToOrderedPoints_comp_toBase K h₁)).symm.trans
        (Category.assoc _ _ _).symm
    _ = (t₂ ≫ o₂) ≫ orderedPointToBase K (k + 2) := by
      rw [distinctSmall_comp_ordered, distinctIsospectralMap_comp_ordered,
        Category.assoc, orderedFirstBlockMap_comp_toBase]
    _ = _ := (Category.assoc _ _ _).trans
      (congrArg (t₂ ≫ ·) (isospectralToOrderedPoints_comp_toBase K h₂))

private def distinctConfigurationPair :
    (V₂ : Scheme.{u}) ⟶ isospectralPair K h₁ h₂ :=
  pullback.lift t₁ t₂ (distinctPair_base K k)

private theorem distinctConfiguration_ideals
    {L : Type u} [Field L] [IsAlgClosed L] (z : Spec (CommRingCat.of L) ⟶ (V₂ : Scheme.{u})) :
    (familyOfAffineHilbertPoint K (k + 2) ((z ≫ t₂) ≫ q₂)).ideal ≤
      (familyOfAffineHilbertPoint K (k + 1) ((z ≫ t₁) ≫ q₁)).ideal := by
  let β := (z ≫ (V₂).ι) ≫ orderedPointToBase K (k + 2)
  let _ : Algebra K L := affinePointAlgebra β
  have hz : β = Spec.algebraMap K L := (affinePointAlgebra_map β).symm
  obtain ⟨p, hp⟩ := exists_orderedPointOf_eq_of_over_base K (z ≫ (V₂).ι) hz
  let b (i : OrderedLabel.{u} (k + 1)) : OrderedLabel.{u} (k + 2) := ⟨Fin.castAdd 1 i.down⟩
  have hb : Function.Injective b := by
    intro i j h
    apply ULift.ext
    exact Fin.castAdd_injective (k + 1) 1 (congrArg ULift.down h)
  have hp_inj : Function.Injective p := by
    let q : PrimeSpectrum L := ⟨⊥, Ideal.isPrime_bot⟩
    apply (orderedPointOf_mem_orderedDistinctOpen_iff K p).mp
    rw [← hp, Scheme.Hom.comp_apply]
    exact (z q).property
  let z₁ := z ≫ distinctPrefix K k
  have hz₁ : z₁ ≫ (V₁).ι = orderedPointOf K (p ∘ b) := by
    calc
      _ = z ≫ (V₂).ι ≫ pr :=
        (Category.assoc _ _ _).trans (congrArg (z ≫ ·) (distinctPrefix_comp_ι K k))
      _ = orderedPointOf K p ≫ pr := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ pr) hp)
      _ = _ := orderedPointOf_comp_orderedFirstBlockMap K (k + 1) 1 p
  obtain ⟨F, hF, hFI⟩ := isospectralDistinctIso_inv_familyIdeal K h₁ z₁ (p ∘ b) (hp_inj.comp hb) hz₁
  obtain ⟨G, hG, hGI⟩ := isospectralDistinctIso_inv_familyIdeal K h₂ z p hp_inj hp
  have hClassF : familyOfAffineHilbertPoint K (k + 1) ((z ≫ t₁) ≫ q₁) = F := by
    apply familyOfAffineHilbertPoint_eq_of_classifying
    change familyToFerrers (S := K) h₁ F = _
    simpa only [Category.assoc, z₁, distinctIsospectralMap] using hF
  have hClassG : familyOfAffineHilbertPoint K (k + 2) ((z ≫ t₂) ≫ q₂) = G := by
    apply familyOfAffineHilbertPoint_eq_of_classifying
    change familyToFerrers (S := K) h₂ G = _
    simpa only [Category.assoc, distinctIsospectralMap] using hG
  rw [hClassF, hClassG, hFI, hGI]
  exact le_iInf fun i ↦ iInf_le _ (b i)

private theorem distinctConfigurationPair_geometricLift (x : (V₂ : Scheme.{u})) :
    ∃ f : Spec (CommRingCat.of (AlgebraicClosure ((V₂ : Scheme.{u}).residueField x))) ⟶ Y,
      f ≫ orderedNestedIncidenceMap K k =
        geometricResiduePoint (V₂ : Scheme.{u}) x ≫ distinctConfigurationPair K k := by
  let z := geometricResiduePoint (V₂ : Scheme.{u}) x
  have hzBase : (z ≫ t₁) ≫ b₁ = (z ≫ t₂) ≫ b₂ := by
    simpa only [Category.assoc] using congrArg (z ≫ ·) (distinctPair_base K k)
  have hzPrefix : (z ≫ t₁) ≫ o₁ = (z ≫ t₂) ≫ o₂ ≫ pr := by
    calc
      _ = z ≫ (V₂).ι ≫ pr := (Category.assoc z t₁ o₁).trans
        (congrArg (z ≫ ·) (distinctSmall_comp_ordered K k))
      _ = z ≫ (t₂ ≫ o₂) ≫ pr := congrArg (fun f ↦ z ≫ f ≫ pr)
        (distinctIsospectralMap_comp_ordered K h₂).symm
      _ = _ := (congrArg (z ≫ ·) (Category.assoc t₂ o₂ pr)).trans
        (Category.assoc z t₂ (o₂ ≫ pr)).symm
  obtain ⟨f, hF, hG⟩ := exists_orderedNestedFirst_fieldPoint K k (z ≫ t₁) (z ≫ t₂)
    hzBase hzPrefix (distinctConfiguration_ideals K k z)
  refine ⟨f, ?_⟩
  apply pullback.hom_ext
  · simpa only [Category.assoc, orderedNestedIncidenceMap_fst, distinctConfigurationPair,
      pullback.lift_fst] using hF
  · simpa only [Category.assoc, orderedNestedIncidenceMap_snd, distinctConfigurationPair,
      pullback.lift_snd] using hG

private instance distinctConfiguration_isReduced : IsReduced (V₂ : Scheme.{u}) := by
  let : IsReduced (orderedPointSpace K (k + 2)) := by
    change IsReduced (Spec (CommRingCat.of (OrderedCoordinateRing K (k + 2))))
    rw [affine_isReduced_iff]
    infer_instance
  exact isReduced_of_isOpenImmersion (V₂).ι

/-- A distinct ordered configuration defines the nested flag given by
removing its last label. -/
def orderedNestedDistinctConfiguration : (V₂ : Scheme.{u}) ⟶ Y :=
  liftClosedOfGeometricPoints (orderedNestedIncidenceMap K k)
    (distinctConfigurationPair K k) (distinctConfigurationPair_geometricLift K k)

private theorem orderedNestedDistinctConfiguration_comp_large :
    orderedNestedDistinctConfiguration K k ≫ g = t₂ := by
  have he := liftClosedOfGeometricPoints_comp (orderedNestedIncidenceMap K k)
    (distinctConfigurationPair K k) (distinctConfigurationPair_geometricLift K k)
  calc
    _ = (orderedNestedDistinctConfiguration K k ≫ orderedNestedIncidenceMap K k) ≫
        pullback.snd _ _ :=
      (congrArg (orderedNestedDistinctConfiguration K k ≫ ·) (orderedNestedIncidenceMap_snd K k)).symm.trans
        (Category.assoc _ _ _).symm
    _ = distinctConfigurationPair K k ≫ pullback.snd _ _ := congrArg (· ≫ pullback.snd _ _) he
    _ = _ := pullback.lift_snd _ _ _

/-- The ordered labels of the nested distinct flag are the original configuration. -/
@[reassoc (attr := simp)]
theorem orderedNestedDistinctConfiguration_comp_fullOrder :
    orderedNestedDistinctConfiguration K k ≫ a = (V₂).ι := by
  rw [← orderedNestedFirstToLarge_toOrdered K k, ← Category.assoc,
    orderedNestedDistinctConfiguration_comp_large, distinctIsospectralMap_comp_ordered]

local notation "W" => orderedVerticalAxisDistinctOpen K (k + 2)
local notation "axis" => orderedAxisInclusion K (n := k + 2) true

private def axisDistinctToPlaneDistinct : (W : Scheme.{u}) ⟶ (V₂ : Scheme.{u}) :=
  (axis).resLE (V₂) (W) (orderedVerticalAxisDistinctOpen_le K (k + 2))

/-- The flags of distinct horizontal-axis points, with their prescribed
ordering, form a section over the distinct part of the axis. -/
def orderedNestedVerticalZeroDistinctSection :
    (W : Scheme.{u}) ⟶ orderedNestedVerticalZero K k :=
  pullback.lift (axisDistinctToPlaneDistinct K k ≫ orderedNestedDistinctConfiguration K k)
    (W).ι
    (by rw [Category.assoc, orderedNestedDistinctConfiguration_comp_fullOrder,
      axisDistinctToPlaneDistinct, Scheme.Hom.resLE_comp_ι])

@[reassoc (attr := simp)]
theorem orderedNestedVerticalZeroDistinctSection_comp_axis :
    orderedNestedVerticalZeroDistinctSection K k ≫ orderedNestedVerticalZeroToAxis K k = (W).ι :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem orderedNestedVerticalZeroDistinctSection_comp_fullOrder :
    orderedNestedVerticalZeroDistinctSection K k ≫ orderedNestedVerticalZeroInclusion K k ≫ a =
      (W).ι ≫ axis := by
  calc
    _ = orderedNestedVerticalZeroDistinctSection K k ≫ orderedNestedVerticalZeroToAxis K k ≫ axis :=
      congrArg (orderedNestedVerticalZeroDistinctSection K k ≫ ·) (orderedNestedVerticalZero_ordered K k)
    _ = _ := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ axis) (orderedNestedVerticalZeroDistinctSection_comp_axis K k))

/-- The actual vertical-coordinate-zero nested locus has dimension at least
the length of the larger family. -/
theorem orderedNestedVerticalZero_topologicalKrullDim_ge :
    ((k + 2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (orderedNestedVerticalZero K k) := by
  rw [← orderedVerticalAxisDistinctOpen_topologicalKrullDim K (k + 2)]
  let f := orderedNestedVerticalZeroDistinctSection K k
  let π := orderedNestedVerticalZeroToAxis K k
  have he : (π : _ → _) ∘ (f : _ → _) = ((W).ι : _ → _) := by
    funext x
    rw [Function.comp_apply, ← Scheme.Hom.comp_apply, orderedNestedVerticalZeroDistinctSection_comp_axis]
  have hEmbed : Topology.IsEmbedding (f : _ → _) :=
    Topology.IsEmbedding.of_comp f.continuous π.continuous
      (he.symm ▸ (W).ι.isOpenEmbedding.isEmbedding)
  exact hEmbed.isInducing.topologicalKrullDim_le

end QtSelection.Geometry.MonomialChart.Atlas
