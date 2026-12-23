import QtSelection.Geometry.Canonical.LabelledProductBaseChange
import QtSelection.Geometry.Character.HaimanTautologicalTensorQuotient

/-!
# The isospectral quotient of the labelled tautological product
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (S : Type u) [CommRing S] [Algebra ℚ S] (k : ℕ)

local notation "n" => (k + 1)
local notation "hn" => Nat.succ_pos k
local notation "H" => hilbertScheme S n
local notation "a" => hilbertToBase S n
local notation "f" => isospectralToHilbert S hn
local notation "π" => hilbertUniversalFamilyToBase S a (𝟙 (H))
private abbrev productOrderedLabels (_ : Type u) (length : ℕ) := OrderedLabel.{u} length
local notation "L" => productOrderedLabels S n

/-- The product over the Hilbert scheme of the labelled universal families. -/
abbrev hilbertLabelledTautologicalProduct : Over H :=
  ∏ᶜ fun _ : L ↦ Over.mk (π)

private def isospectralLabelOver (i : L) : Over.mk (f) ⟶ Over.mk (π) :=
  Over.homMk (isospectralToTautologicalLabel S k i) (isospectralToTautologicalLabel_comp_base S k i)

/-- The isospectral Hilbert scheme maps into the product by the evaluations at its labels. -/
def isospectralToLabelledTautologicalProduct : Over.mk (f) ⟶ hilbertLabelledTautologicalProduct S k :=
  Pi.lift (isospectralLabelOver S k)

local notation "Prod" => hilbertLabelledTautologicalProduct S k
local notation "q" => isospectralToLabelledTautologicalProduct S k

variable (D : FerrersIndex.{u} (k + 1))

local notation "j" => ferrersChartInclusion S hn D
local notation "PB" => Over.pullback (j)

/-- The standard isospectral chart identifies with the pullback of the global projection. -/
def reducedOrderedChartPullbackIso :
    reducedOrderedChartOver S D ≅ (PB).obj (Over.mk (f)) :=
  Over.isoMk (isospectralChartInclusion_isPullback S hn D).isoPullback
    (isospectralChartInclusion_isPullback S hn D).isoPullback_hom_snd

/-- The labelled chart ring presents the pullback of the global labelled product. -/
def hilbertLabelledTautologicalProductChartIso :
    (PB).obj (Prod) ≅ orderedChartLabelledOver S D :=
  labelledOverProductBaseChangeIso (j) (Over.mk (π)) _ (orderedChartLabelledFanIsLimit S D)
    (fun _ ↦ (tautologicalFamilyChartPullbackIso S k D).symm)

local notation "eX" => reducedOrderedChartPullbackIso S k D
local notation "eP" => hilbertLabelledTautologicalProductChartIso S k D
local notation "eZ" => tautologicalFamilyChartPullbackIso S k D
local notation "qD" => isospectralChartToLabelledFamilies S D hn
local notation "projD" => (orderedChartLabelledFan S D).proj

private theorem isospectralLabelOver_chart (i : L) :
    (eX).hom ≫ (PB).map (isospectralLabelOver S k i) =
      (qD) ≫ (projD) i ≫ (eZ).hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst]
    change (eX).hom.left ≫ pullback.fst (f) (j) ≫ isospectralToTautologicalLabel S k i =
      (qD).left ≫ ((projD) i).left ≫ (eZ).hom.left ≫ pullback.fst (π) (j)
    have hx : (eX).hom.left ≫ pullback.fst (f) (j) = isospectralChartInclusion S hn D :=
      (isospectralChartInclusion_isPullback S hn D).isoPullback_hom_fst
    have hLabel : (qD).left ≫ ((projD) i).left =
        Spec.map (CommRingCat.ofHom (reducedOrderedChartLabelMap S D hn i).toRingHom) := by
      change Spec.map (CommRingCat.ofHom (orderedChartTautologicalQuotient S D hn)) ≫
        Spec.map (CommRingCat.ofHom (orderedChartLabelledInclusion S D i).toRingHom) = _
      rw [← Spec.map_comp]
      rfl
    rw [← Category.assoc (eX).hom.left, hx, isospectralChartInclusion_comp_toTautologicalLabel,
      ← Category.assoc (qD).left, hLabel, isospectralChartLabel_comp_familyChartPullbackIso]
  · exact (Over.w (_ ≫ _)).trans (Over.w (_ ≫ _)).symm

/-- In Ferrers chart coordinates the global labelled map is the explicit
surjective tautological tensor-algebra map. -/
theorem isospectralToLabelledTautologicalProduct_chart :
    (eX).hom ≫ (PB).map (q) ≫ (eP).hom = qD := by
  apply (orderedChartLabelledFanIsLimit S D).hom_ext
  rintro ⟨i⟩
  change ((eX).hom ≫ (PB).map (q) ≫ (eP).hom) ≫ (projD) i = qD ≫ (projD) i
  simp only [Category.assoc]
  rw [hilbertLabelledTautologicalProductChartIso, labelledOverProductBaseChangeIso_hom_proj,
    ← Functor.map_comp_assoc]
  have hProj : (q) ≫ Pi.π (fun _ : L ↦ Over.mk (π)) i = isospectralLabelOver S k i :=
    Pi.lift_comp_π (isospectralLabelOver S k) i
  rw [hProj, ← Category.assoc (eX).hom, isospectralLabelOver_chart S k D i]
  simp [Category.assoc]

omit D

private theorem labelledMapPullback_isPullback {B B' : Scheme.{u}} {T T' : Over B}
    (g : B' ⟶ B) (m : T ⟶ T') :
    IsPullback (pullback.fst T.hom g) ((Over.pullback g).map m).left m.left (pullback.fst T'.hom g) := by
  have h : IsPullback (((Over.pullback g).map m).left ≫ pullback.snd T'.hom g)
      (pullback.fst T.hom g) g (m.left ≫ T'.hom) := by
    have hSnd : ((Over.pullback g).map m).left ≫ pullback.snd T'.hom g = pullback.snd T.hom g :=
      Over.w ((Over.pullback g).map m)
    rw [hSnd, Over.w m]
    exact (IsPullback.of_hasPullback T.hom g).flip
  apply (h.of_right ?_ (IsPullback.of_hasPullback T'.hom g).flip).flip
  change pullback.lift _ _ _ ≫ pullback.fst T'.hom g = pullback.fst T.hom g ≫ m.left
  exact pullback.lift_fst _ _ _

/-- The map to the labelled tautological product is a closed immersion.
Equivalently, the tautological tensor algebra surjects onto the
isospectral direct image algebra. -/
instance isospectralToLabelledTautologicalProduct_isClosedImmersion : IsClosedImmersion (q).left := by
  let cover := ((glueData S ferrersWords (ferrersWords_hasOne hn)).openCover).pullback₁ (Prod).hom
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) cover
  intro T
  let jT := ferrersChartInclusion S hn T
  let b := ((Over.pullback jT).map (q)).left
  let eXT := reducedOrderedChartPullbackIso S k T
  let ePT := hilbertLabelledTautologicalProductChartIso S k T
  let qT := isospectralChartToLabelledFamilies S T hn
  let h := labelledMapPullback_isPullback jT (q)
  change IsClosedImmersion (pullback.snd (q).left (pullback.fst (Prod).hom jT))
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) h.isoPullback.hom _).mp
  rw [h.isoPullback_hom_snd]
  change IsClosedImmersion b
  have hq : eXT.hom.left ≫ b ≫ ePT.hom.left = qT.left :=
    congrArg (fun t : reducedOrderedChartOver S T ⟶ orderedChartLabelledOver S T ↦ t.left)
      (isospectralToLabelledTautologicalProduct_chart S k T)
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) eXT.hom.left b).mp
  apply (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ ePT.hom.left).mp
  rw [Category.assoc, hq]
  infer_instance

/-- The labelled product is affine over the Hilbert scheme. -/
instance hilbertLabelledTautologicalProduct_isAffineHom : IsAffineHom (Prod).hom := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsAffineHom)
    ((glueData S ferrersWords (ferrersWords_hasOne hn)).openCover)
  intro T
  let jT := ferrersChartInclusion S hn T
  let ePT := hilbertLabelledTautologicalProductChartIso S k T
  change IsAffineHom (pullback.snd (Prod).hom jT)
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsAffineHom) ePT.inv.left _).mp
  change IsAffineHom (ePT.inv.left ≫ ((Over.pullback jT).obj (Prod)).hom)
  rw [Over.w ePT.inv]
  change IsAffineHom (Spec.algebraMap (CoordinateRing S (ferrersWords T)) (orderedChartLabelledRing S T))
  infer_instance

/-- On every affine open of the Hilbert scheme, the actual tensor-algebra
restriction map is surjective onto the isospectral algebra of that open. -/
theorem isospectralToLabelledTautologicalProduct_app_surjective (U : (H).Opens) (hU : IsAffineOpen U) :
    Function.Surjective ((q).left.app ((Prod).hom ⁻¹ᵁ U)) :=
  (q).left.app_surjective _ (hU.preimage (Prod).hom)

end QtSelection.Geometry.Character
