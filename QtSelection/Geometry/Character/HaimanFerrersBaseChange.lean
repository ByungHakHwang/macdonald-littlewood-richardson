import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedLargerFerrersOpen
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualDerivedAllLengths

/-!
# The ordered nested comparison over the larger Ferrers chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SheafOfModules
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K]
  {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))

local notation "A" => CoordinateRing K (ferrersWords E)
local notation "B" => reducedOrderedChartRing K E
local notation "q₂" => isospectralToHilbert K (Nat.succ_pos (k + 1))
local notation "a" => orderedNestedFirstToNested K k
local notation "g" => orderedNestedFirstToLarge K k
local notation "p₂" => nestedHilbertSecondProjection K (k + 1) ((k + 1) + 1)
local notation "j" => ferrersChartInclusion K (Nat.succ_pos (k + 1)) E

variable (T : Type u) [CommRing T] [Algebra (CoordinateRing K (ferrersWords E)) T]

private abbrev ferrersChangeOfBase : Spec (CommRingCat.of T) ⟶ hilbertScheme K ((k + 1) + 1) :=
  Spec.algebraMap A T ≫ j

local notation "z" => ferrersChangeOfBase K E T

/-- The larger ordered Hilbert scheme over the chosen Ferrers coefficient
extension. -/
abbrev haimanFerrersLarger := pullback z q₂

/-- The ordinary nested incidence over the same coefficient extension. -/
abbrev haimanFerrersOrdinary := pullback z p₂

/-- The ordered nested incidence over the same coefficient extension. -/
abbrev haimanFerrersOrdered := pullback z (g ≫ q₂)

local notation "X" => haimanFerrersLarger K E T
local notation "N" => haimanFerrersOrdinary K E T
local notation "Y" => haimanFerrersOrdered K E T

/-- The localized proper projection to the larger ordered scheme. -/
def haimanFerrersToLarger : Y ⟶ X :=
  pullback.lift (pullback.fst z (g ≫ q₂)) (pullback.snd z (g ≫ q₂) ≫ g)
    (by rw [Category.assoc, pullback.condition])

@[reassoc]
theorem haimanFerrersToLarger_toBase :
    haimanFerrersToLarger K E T ≫ pullback.fst z q₂ = pullback.fst z (g ≫ q₂) :=
  pullback.lift_fst _ _ _

theorem haimanFerrersToLarger_isPullback :
    IsPullback (haimanFerrersToLarger K E T) (pullback.snd z (g ≫ q₂)) (pullback.snd z q₂) g := by
  have hl : haimanFerrersToLarger K E T ≫ pullback.fst z q₂ = pullback.fst z (g ≫ q₂) :=
    pullback.lift_fst _ _ _
  have hr : haimanFerrersToLarger K E T ≫ pullback.snd z q₂ = pullback.snd z (g ≫ q₂) ≫ g :=
    pullback.lift_snd _ _ _
  apply IsPullback.of_right _ hr (IsPullback.of_hasPullback z q₂)
  rw [hl]
  exact IsPullback.of_hasPullback _ _

/-- The localized finite map that forgets the smaller-member labeling. -/
def haimanFerrersToOrdinary : Y ⟶ N :=
  pullback.lift (pullback.fst z (g ≫ q₂)) (pullback.snd z (g ≫ q₂) ≫ a)
    (by rw [Category.assoc, ← orderedNestedFirstToLarge_toHilbert, pullback.condition])

@[reassoc]
theorem haimanFerrersToOrdinary_toBase :
    haimanFerrersToOrdinary K E T ≫ pullback.fst z p₂ = pullback.fst z (g ≫ q₂) :=
  pullback.lift_fst _ _ _

theorem haimanFerrersToOrdinary_isPullback :
    IsPullback (haimanFerrersToOrdinary K E T) (pullback.snd z (g ≫ q₂)) (pullback.snd z p₂) a := by
  have hl : haimanFerrersToOrdinary K E T ≫ pullback.fst z p₂ = pullback.fst z (g ≫ q₂) :=
    pullback.lift_fst _ _ _
  have hr : haimanFerrersToOrdinary K E T ≫ pullback.snd z p₂ = pullback.snd z (g ≫ q₂) ≫ a :=
    pullback.lift_snd _ _ _
  apply IsPullback.of_right _ hr (IsPullback.of_hasPullback z p₂)
  rw [hl, ← orderedNestedFirstToLarge_toHilbert]
  exact IsPullback.of_hasPullback _ _

instance haimanFerrersToOrdinary_isFinite : IsFinite (haimanFerrersToOrdinary K E T) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (haimanFerrersToOrdinary_isPullback K E T).flip
    (inferInstance : IsFinite a)

/-- Under the predecessor flatness hypothesis the ordered incidence is
finite flat over the ordinary one. -/
instance haimanFerrersToOrdinary_flat [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))] :
    Flat (haimanFerrersToOrdinary K E T) :=
  MorphismProperty.of_isPullback (P := @Flat) (haimanFerrersToOrdinary_isPullback K E T).flip
    (orderedNestedFirstToNested_flat_of_smaller_flat K k)

/-- The larger ordered base is the actual affine scalar extension of the
reduced Ferrers chart ring. -/
def haimanFerrersLargerIsoSpec :
    X ≅ Spec (CommRingCat.of (T ⊗[A] B)) := by
  let r := Spec.algebraMap A T
  let h := IsPullback.of_hasPullback r (reducedOrderedChartToChart K E)
  let H := isospectralChartInclusion_isPullback K (Nat.succ_pos (k + 1)) E
  let G := h.flip.paste_horiz H
  exact G.flip.isoPullback.symm ≪≫ pullback.congrHom rfl
    (reducedOrderedChartToChart_eq K E) ≪≫ pullbackSpecIso A T B

@[reassoc]
theorem haimanFerrersLargerIsoSpec_inv_toBase :
    (haimanFerrersLargerIsoSpec K E T).inv ≫ pullback.fst z q₂ =
      Spec.algebraMap T (T ⊗[A] B) := by
  simp [haimanFerrersLargerIsoSpec]
  rfl

instance haimanFerrersLarger_isAffine : IsAffine X :=
  isAffine_of_isAffineHom (pullback.fst z q₂)

/-- The canonical structure comparison descends to any flat change of the
larger Ferrers chart, in particular to a maximal localization. -/
theorem haimanFerrers_structureComparisonIsIso [Flat (Spec.algebraMap A T)]
    (h : StructureComparisonIsIso g) : StructureComparisonIsIso (haimanFerrersToLarger K E T) := by
  let : Flat z := inferInstanceAs (Flat (Spec.algebraMap A T ≫ j))
  let : IsLocallyNoetherian (isospectralHilbertScheme K (Nat.succ_pos (k + 1))) :=
    LocallyOfFiniteType.isLocallyNoetherian (q₂ ≫ hilbertToBase K ((k + 1) + 1))
  exact structureComparisonIsIso_of_flat_baseChange (haimanFerrersToLarger_isPullback K E T).flip h

/-- Localization at a prime of the larger Ferrers chart is a flat base change. -/
instance haimanFerrers_algebraMap_atPrime_flat (p : Ideal A) [p.IsPrime] :
    Flat (Spec.algebraMap A (Localization.AtPrime p)) := by
  rw [Spec.algebraMap, Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ p.primeCompl)

/-- The scheme comparison identifies regular functions on the localized
ordered nested source with the actual larger ordered affine algebra. -/
def haimanFerrersOrderedGlobalSectionsIso [Flat (Spec.algebraMap A T)]
    (h : StructureComparisonIsIso g) :
    CommRingCat.of (T ⊗[A] B) ≅ Γ(Y, ⊤) := by
  let : HasDerivedCategory.{u + 1} (X).Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (Y).Modules := HasDerivedCategory.standard _
  let η := haimanFerrersLargerIsoSpec K E T
  have : IsIso (structurePushforwardComparisonPlus (haimanFerrersToLarger K E T)) :=
    haimanFerrers_structureComparisonIsIso K E T h
  have : IsIso (haimanFerrersToLarger K E T).appTop :=
    isIso_appTop_of_isIso_structurePushforwardComparisonPlus _
  exact (Scheme.ΓSpecIso _).symm ≪≫ asIso η.hom.appTop ≪≫ asIso (haimanFerrersToLarger K E T).appTop

/-- The global sections isomorphism respects the actual structure map
from the localized Ferrers coefficient ring. -/
theorem haimanFerrersOrderedGlobalSectionsIso_commutes [Flat (Spec.algebraMap A T)]
    (h : StructureComparisonIsIso g) :
    CommRingCat.ofHom (algebraMap T (T ⊗[A] B)) ≫
        (haimanFerrersOrderedGlobalSectionsIso K E T h).hom =
      (Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ (pullback.fst z (g ≫ q₂)).appTop := by
  let e := haimanFerrersLargerIsoSpec K E T
  let j' := haimanFerrersToLarger K E T
  let R' := T ⊗[A] B
  have he : (j' ≫ e.hom) ≫ Spec.algebraMap T R' = pullback.fst z (g ≫ q₂) := by
    rw [Category.assoc, ← haimanFerrersLargerIsoSpec_inv_toBase K E T]
    change j' ≫ e.hom ≫ e.inv ≫ pullback.fst z q₂ = _
    rw [Iso.hom_inv_id_assoc]
    exact haimanFerrersToLarger_toBase K E T
  change CommRingCat.ofHom (algebraMap T R') ≫
    ((Scheme.ΓSpecIso (CommRingCat.of R')).inv ≫ e.hom.appTop ≫ j'.appTop) = _
  rw [← Category.assoc (CommRingCat.ofHom (algebraMap T R')), Scheme.ΓSpecIso_inv_naturality]
  simpa only [Scheme.Hom.comp_appTop, Category.assoc, Spec.algebraMap] using
    congrArg (fun q : Y ⟶ Spec (CommRingCat.of T) ↦ (Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ q.appTop) he

/-- All positive structure cohomology vanishes on the localized ordered
nested source. -/
theorem haimanFerrers_isZero_positiveStructureHgroup [Flat (Spec.algebraMap A T)]
    (h : StructureComparisonIsIso g) (i : ℕ) (hi : 0 < i) :
    IsZero (Hgroup (Y).ringCatSheaf ⊤ i (structureModule Y)) := by
  let : HasDerivedCategory.{u + 1} (X).Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (Y).Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (AddCommGrpCat.{u}) := HasDerivedCategory.standard _
  have : IsIso (structurePushforwardComparisonPlus (haimanFerrersToLarger K E T)) :=
    haimanFerrers_structureComparisonIsIso K E T h
  simpa only [Scheme.Hom.preimage_top] using
    isZero_structureHgroup_preimage_of_isIso_structurePushforwardComparisonPlus
      (haimanFerrersToLarger K E T) ⊤ (isAffineOpen_top X) i hi

end QtSelection.Geometry.Character
