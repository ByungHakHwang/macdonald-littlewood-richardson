import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedLargerFerrersProjective

/-!
# The projective presentation of Haiman's localized ordinary scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing K (ferrersWords E)
local notation "G" => ferrersLargerUniversalFamily K E
local notation "r" => Spec.algebraMap A T
local notation "p₂" => nestedHilbertSecondProjection K (k + 1) ((k + 1) + 1)
local notation "z" => r ≫ ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
local notation "N" => haimanFerrersOrdinary K E T
local notation "U" => pullback r (fixedLargerNestedToBase K A G)
set_option hygiene true

variable (K : Type u) [Field K]
  {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]

omit [Algebra K T] [IsScalarTower K A T] in
private theorem haimanFerrersOrdinary_isPullback :
    IsPullback (pullback.fst r (fixedLargerNestedToBase K A G))
      (pullback.snd r (fixedLargerNestedToBase K A G) ≫ fixedLargerNestedToNested K A G)
      (z) p₂ := by
  let x := ((hilbertFamilyNaturalIso K ((k + 1) + 1)).hom.app (CommAlgCat.of K A) G).val
  let H := IsPullback.of_hasPullback x p₂
  let H' := IsPullback.of_hasPullback r (fixedLargerNestedToBase K A G)
  have h := H'.paste_vert H
  change IsPullback (pullback.fst r (fixedLargerNestedToBase K A G))
    (pullback.snd r (fixedLargerNestedToBase K A G) ≫ fixedLargerNestedToNested K A G)
    (r ≫ x) p₂ at h
  rwa [show x = ferrersChartInclusion K (Nat.succ_pos (k + 1)) E from
    ferrersLargerUniversalFamily_classifying K E] at h

/-- The ordinary term in the localized Haiman diagram is the ordinary
nested incidence after extending coefficients on the larger Ferrers chart. -/
def haimanFerrersOrdinaryIso : N ≅ U :=
  (haimanFerrersOrdinary_isPullback K E T).isoPullback.symm

omit [Algebra K T] [IsScalarTower K A T] in
@[reassoc]
theorem haimanFerrersOrdinaryIso_hom_fst :
    (haimanFerrersOrdinaryIso K E T).hom ≫ pullback.fst r (fixedLargerNestedToBase K A G) =
      pullback.fst (z) p₂ := by
  let H := haimanFerrersOrdinary_isPullback K E T
  change H.isoPullback.inv ≫ _ = _
  refine (congrArg (H.isoPullback.inv ≫ ·) H.isoPullback_hom_fst.symm).trans ?_
  exact H.isoPullback.inv_hom_id_assoc _

omit [Algebra K T] [IsScalarTower K A T] in
@[reassoc]
theorem haimanFerrersOrdinaryIso_hom_toNested :
    (haimanFerrersOrdinaryIso K E T).hom ≫
      (pullback.snd r (fixedLargerNestedToBase K A G) ≫ fixedLargerNestedToNested K A G) =
      pullback.snd (z) p₂ := by
  let H := haimanFerrersOrdinary_isPullback K E T
  change H.isoPullback.inv ≫ _ = _
  refine (congrArg (H.isoPullback.inv ≫ ·) H.isoPullback_hom_snd.symm).trans ?_
  exact H.isoPullback.inv_hom_id_assoc _

@[reassoc]
theorem haimanFerrersOrdinaryToNested_overBase :
    pullback.snd (z) p₂ ≫ nestedHilbertToBase K (k + 1) ((k + 1) + 1) =
      pullback.fst (z) p₂ ≫ Spec.algebraMap K T := by
  let x := ((hilbertFamilyNaturalIso K ((k + 1) + 1)).hom.app (CommAlgCat.of K A) G).val
  have hx : x = ferrersChartInclusion K (Nat.succ_pos (k + 1)) E :=
    ferrersLargerUniversalFamily_classifying K E
  have hxOver : x ≫ hilbertToBase K ((k + 1) + 1) = Spec.algebraMap K A :=
    ((hilbertFamilyNaturalIso K ((k + 1) + 1)).hom.app (CommAlgCat.of K A) G).property
  have h : ferrersChartInclusion K (Nat.succ_pos (k + 1)) E ≫
      hilbertToBase K ((k + 1) + 1) = Spec.algebraMap K A :=
    (congrArg (fun f ↦ f ≫ hilbertToBase K ((k + 1) + 1)) hx).symm.trans hxOver
  have hOver : (z) ≫ hilbertToBase K ((k + 1) + 1) = Spec.algebraMap K T := by
    rw [Category.assoc, h, Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun a : K →+* T ↦ Spec.map (CommRingCat.ofHom a))
      (IsScalarTower.algebraMap_eq K A T).symm
  calc
    pullback.snd (z) p₂ ≫ nestedHilbertToBase K (k + 1) ((k + 1) + 1) =
        (pullback.snd (z) p₂ ≫ p₂) ≫ hilbertToBase K ((k + 1) + 1) := by
      rw [Category.assoc]
      exact congrArg (pullback.snd (z) p₂ ≫ ·) (nestedHilbertToBase_eq_second (S := K))
    _ = (pullback.fst (z) p₂ ≫ (z)) ≫ hilbertToBase K ((k + 1) + 1) :=
      congrArg (· ≫ hilbertToBase K ((k + 1) + 1)) (pullback.condition (f := z) (g := p₂)).symm
    _ = pullback.fst (z) p₂ ≫ Spec.algebraMap K T :=
      (Category.assoc _ _ _).trans (congrArg (pullback.fst (z) p₂ ≫ ·) hOver)

/-- The actual localized ordinary term embeds into the projective space
whose Serre twist and canonical trace are already available. -/
def haimanFerrersOrdinaryToProjective : N ⟶ Canonical.projectiveSpace T (k + 1) :=
  (haimanFerrersOrdinaryIso K E T).hom ≫ ferrersOrdinaryNestedPullbackToProjective K E T

instance haimanFerrersOrdinaryToProjective_isClosedImmersion :
    IsClosedImmersion (haimanFerrersOrdinaryToProjective K E T) := by
  unfold haimanFerrersOrdinaryToProjective
  infer_instance

@[reassoc]
theorem haimanFerrersOrdinaryToProjective_comp_toBase :
    haimanFerrersOrdinaryToProjective K E T ≫ Canonical.projectiveSpaceToSpec T (k + 1) =
      pullback.fst (z) p₂ := by
  rw [haimanFerrersOrdinaryToProjective, Category.assoc,
    ferrersOrdinaryNestedPullbackToProjective_comp_toBase, haimanFerrersOrdinaryIso_hom_fst]

end QtSelection.Geometry.Character
