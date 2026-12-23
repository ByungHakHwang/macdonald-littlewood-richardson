import QtSelection.Geometry.Character.GraphClosureEmptyInputAmbient
import QtSelection.Geometry.Character.GraphClosureGlobalSign

/-!
# Ordered matching with an empty input

Appending an empty block reduces to the ordered point map of the surviving
input. The comparison retains both ordered Hilbert projections.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

section OrderedPoints

variable (S : Type u) [CommRing S]

private theorem orderedPointCastMap {a b : ℕ} (h : b = a) :
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.rename (R := S) fun i : OrderedLabel.{u} a × Bool ↦
        ((⟨Fin.cast h.symm i.1.down⟩ : OrderedLabel.{u} b), i.2)).toRingHom) =
      eqToHom (congrArg (orderedPointSpace S) h) := by
  subst b
  have hr : (fun i : OrderedLabel.{u} a × Bool ↦
      ((⟨Fin.cast rfl i.1.down⟩ : OrderedLabel.{u} a), i.2)) = id := by
    funext i
    apply Prod.ext
    · apply ULift.ext
      rfl
    · rfl
  rw [hr, MvPolynomial.rename_id]
  exact Spec.map_id _

/-- The surviving ordered block is reindexed by the left unit equality of lengths. -/
theorem orderedSecondBlockMap_emptyLeft (n : ℕ) :
    orderedSecondBlockMap S 0 n = eqToHom (congrArg (orderedPointSpace S) (Nat.zero_add n)) := by
  change Spec.map (CommRingCat.ofHom
    (MvPolynomial.rename (R := S) fun i : OrderedLabel.{u} n × Bool ↦
      ((⟨Fin.natAdd 0 i.1.down⟩ : OrderedLabel.{u} (0 + n)), i.2)).toRingHom) = _
  have h : (fun i : OrderedLabel.{u} n × Bool ↦
      ((⟨Fin.natAdd 0 i.1.down⟩ : OrderedLabel.{u} (0 + n)), i.2)) =
      (fun i : OrderedLabel.{u} n × Bool ↦
      ((⟨Fin.cast (Nat.zero_add n).symm i.1.down⟩ : OrderedLabel.{u} (0 + n)), i.2)) := by
    funext i
    apply Prod.ext
    · apply ULift.ext
      apply Fin.ext
      exact Nat.zero_add _
    · rfl
  rw [h]
  exact orderedPointCastMap S (Nat.zero_add n)

/-- With empty right block the first block consists of all the labels. -/
theorem orderedFirstBlockMap_emptyRight (n : ℕ) :
    orderedFirstBlockMap S n 0 = 𝟙 (orderedPointSpace S n) := by
  change Spec.map (CommRingCat.ofHom
    (MvPolynomial.rename (R := S) fun i : OrderedLabel.{u} n × Bool ↦
      ((⟨Fin.castAdd 0 i.1.down⟩ : OrderedLabel.{u} n), i.2)).toRingHom) = _
  have h : (fun i : OrderedLabel.{u} n × Bool ↦
      ((⟨Fin.castAdd 0 i.1.down⟩ : OrderedLabel.{u} n), i.2)) = id := by
    funext i
    apply Prod.ext
    · apply ULift.ext
      apply Fin.ext
      rfl
    · rfl
  rw [h, MvPolynomial.rename_id]
  exact Spec.map_id _

@[reassoc]
theorem isospectralToOrderedPointsZero_over_base :
    isospectralToOrderedPointsZero S ≫ orderedPointToBase S 0 = isospectralToHilbertZero S := by
  have hz : orderedToSymmetricPointSpace S 0 ≫ symmetricPointToBase S 0 = orderedPointToBase S 0 := by
    rw [← symmetricCycleMap_comp_toBase, ← Category.assoc,
      orderedToSymmetricPointSpace_comp_symmetricCycleMap, orderedCycleMap_comp_toBase]
  let a := emptyHilbertChow S
  let b := orderedToSymmetricPointSpace S 0
  change (schemeReductionι (pullback a b) ≫ pullback.snd a b) ≫ orderedPointToBase S 0 =
    schemeReductionι (pullback a b) ≫ pullback.fst a b
  rw [← hz, Category.assoc, ← pullback.condition_assoc, emptyHilbertChow_comp_toBase]
  change schemeReductionι (pullback a b) ≫ pullback.fst a b ≫ 𝟙 _ =
    schemeReductionι (pullback a b) ≫ pullback.fst a b
  rw [Category.comp_id]

private def orderedPairAppendOverBase {X Y : Scheme.{u}} {a b : ℕ}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))
    (x : X ⟶ orderedPointSpace S a) (y : Y ⟶ orderedPointSpace S b)
    (hx : x ≫ orderedPointToBase S a = f) (hy : y ≫ orderedPointToBase S b = g) :
    pullback f g ⟶ orderedPointSpace S (a + b) :=
  pullback.map f g (orderedPointToBase S a) (orderedPointToBase S b) x y (𝟙 _)
    ((Category.comp_id _).trans hx.symm) ((Category.comp_id _).trans hy.symm) ≫ orderedAppendMap S a b

@[reassoc]
private theorem orderedPairAppendOverBase_fst {X Y : Scheme.{u}} {a b : ℕ}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))
    (x : X ⟶ orderedPointSpace S a) (y : Y ⟶ orderedPointSpace S b)
    (hx : x ≫ orderedPointToBase S a = f) (hy : y ≫ orderedPointToBase S b = g) :
    orderedPairAppendOverBase S f g x y hx hy ≫ orderedFirstBlockMap S a b =
      pullback.fst f g ≫ x := by
  simp [orderedPairAppendOverBase, pullback.map]

@[reassoc]
private theorem orderedPairAppendOverBase_snd {X Y : Scheme.{u}} {a b : ℕ}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))
    (x : X ⟶ orderedPointSpace S a) (y : Y ⟶ orderedPointSpace S b)
    (hx : x ≫ orderedPointToBase S a = f) (hy : y ≫ orderedPointToBase S b = g) :
    orderedPairAppendOverBase S f g x y hx hy ≫ orderedSecondBlockMap S a b =
      pullback.snd f g ≫ y := by
  simp [orderedPairAppendOverBase, pullback.map]

private theorem orderedPairAppendOverBase_toBase {X Y : Scheme.{u}} {a b : ℕ}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))
    (x : X ⟶ orderedPointSpace S a) (y : Y ⟶ orderedPointSpace S b)
    (hx : x ≫ orderedPointToBase S a = f) (hy : y ≫ orderedPointToBase S b = g) :
    orderedPairAppendOverBase S f g x y hx hy ≫ orderedPointToBase S (a + b) = pullback.fst f g ≫ f := by
  rw [← orderedFirstBlockMap_comp_toBase S a b, ← Category.assoc, orderedPairAppendOverBase_fst,
    Category.assoc, hx]

private def positiveHilbertIso {a : ℕ} (ha : 0 < a) : ferrersScheme S ha ≅ hilbertScheme S a := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ a => exact Iso.refl _

@[reassoc]
private theorem positiveHilbertIso_hom_toBase {a : ℕ} (ha : 0 < a) :
    (positiveHilbertIso S ha).hom ≫ hilbertToBase S a = ferrersToBase S ha := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ a => exact Category.id_comp _

end OrderedPoints

section SingleInput

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n)

local notation "z" => isospectralToHilbertZero S
local notation "s" => isospectralToBase S hn
local notation "o" => isospectralToOrderedPoints S hn
local notation "hL" => Nat.add_pos_right 0 hn

/-- The actual ordered input product for an empty left block. -/
abbrev emptyLeftIsospectralPair : Scheme.{u} := pullback z s

/-- The actual ordered input product for an empty right block. -/
abbrev emptyRightIsospectralPair : Scheme.{u} := pullback s z

/-- Remove the length-zero isospectral factor from the left. -/
def emptyLeftIsospectralPairIso [IsReduced S] :
    emptyLeftIsospectralPair S hn ≅ isospectralHilbertScheme S hn := by
  let : IsIso (pullback.snd z s) := (IsPullback.of_hasPullback z s).isIso_snd_of_isIso
  exact asIso (pullback.snd z s)

/-- Remove the length-zero isospectral factor from the right. -/
def emptyRightIsospectralPairIso [IsReduced S] :
    emptyRightIsospectralPair S hn ≅ isospectralHilbertScheme S hn := by
  let : IsIso (pullback.fst s z) := (IsPullback.of_hasPullback s z).isIso_fst_of_isIso
  exact asIso (pullback.fst s z)

/-- Actual append of the empty left list and the surviving right list. -/
def emptyLeftIsospectralPairAppend : emptyLeftIsospectralPair S hn ⟶ orderedPointSpace S (0 + n) :=
  orderedPairAppendOverBase S z s (isospectralToOrderedPointsZero S) o
    (isospectralToOrderedPointsZero_over_base S) (isospectralToOrderedPoints_comp_toBase S hn)

/-- Actual append of the surviving left list and the empty right list. -/
def emptyRightIsospectralPairAppend : emptyRightIsospectralPair S hn ⟶ orderedPointSpace S (n + 0) :=
  orderedPairAppendOverBase S s z o (isospectralToOrderedPointsZero S)
    (isospectralToOrderedPoints_comp_toBase S hn) (isospectralToOrderedPointsZero_over_base S)

@[reassoc]
theorem emptyLeftIsospectralPairAppend_normalize [IsReduced S] :
    emptyLeftIsospectralPairAppend S hn ≫ orderedSecondBlockMap S 0 n =
      (emptyLeftIsospectralPairIso S hn).hom ≫ o :=
  orderedPairAppendOverBase_snd S z s _ _ _ _

theorem emptyRightIsospectralPairAppend_normalize [IsReduced S] :
    emptyRightIsospectralPairAppend S hn = (emptyRightIsospectralPairIso S hn).hom ≫ o := by
  have h : emptyRightIsospectralPairAppend S hn ≫ orderedFirstBlockMap S n 0 =
      (emptyRightIsospectralPairIso S hn).hom ≫ o :=
    orderedPairAppendOverBase_fst S s z _ _ _ _
  rw [orderedFirstBlockMap_emptyRight] at h
  exact (Category.comp_id _).symm.trans h

private def isospectralLengthIso {a b : ℕ} (h : a = b) (ha : 0 < a) (hb : 0 < b) :
    isospectralHilbertScheme S ha ≅ isospectralHilbertScheme S hb := by
  subst b
  exact Iso.refl _

private theorem isospectralLengthIso_hom_toOrdered {a b : ℕ} (h : a = b) (ha : 0 < a) (hb : 0 < b) :
    (isospectralLengthIso S h ha hb).hom ≫ isospectralToOrderedPoints S hb =
      isospectralToOrderedPoints S ha ≫ eqToHom (congrArg (orderedPointSpace S) h) := by
  subst b
  simp [isospectralLengthIso]

/-- The literal ordered matching after appending a length-zero block on the left. -/
abbrev emptyLeftOrderedNativeMatching : Scheme.{u} :=
  pullback (emptyLeftIsospectralPairAppend S hn) (isospectralToOrderedPoints S hL)

/-- The literal ordered matching after appending a length-zero block on the right. -/
abbrev emptyRightOrderedNativeMatching : Scheme.{u} := pullback (emptyRightIsospectralPairAppend S hn) o

/-- Removing the empty left input retains the two surviving ordered points. -/
def emptyLeftOrderedNativeMatchingIso [IsReduced S] :
    emptyLeftOrderedNativeMatching S hn ≅ emptyInputOrderedMatching S hn := by
  let : IsIso (orderedSecondBlockMap S 0 n) := by
    rw [orderedSecondBlockMap_emptyLeft]
    infer_instance
  exact asIso (pullback.map (emptyLeftIsospectralPairAppend S hn)
    (isospectralToOrderedPoints S hL) o o (emptyLeftIsospectralPairIso S hn).hom
    (isospectralLengthIso S (Nat.zero_add n) hL hn).hom (orderedSecondBlockMap S 0 n)
    (emptyLeftIsospectralPairAppend_normalize S hn) (by
      rw [orderedSecondBlockMap_emptyLeft]
      exact (isospectralLengthIso_hom_toOrdered S (Nat.zero_add n) hL hn).symm))

/-- Removing the empty right input retains the two surviving ordered points. -/
def emptyRightOrderedNativeMatchingIso [IsReduced S] :
    emptyRightOrderedNativeMatching S hn ≅ emptyInputOrderedMatching S hn :=
  asIso (pullback.map (emptyRightIsospectralPairAppend S hn) o o o
    (emptyRightIsospectralPairIso S hn).hom (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (emptyRightIsospectralPairAppend_normalize S hn)) (by simp))

@[reassoc]
theorem emptyLeftOrderedNativeMatchingIso_hom_fst [IsReduced S] :
    (emptyLeftOrderedNativeMatchingIso S hn).hom ≫ pullback.fst o o =
      pullback.fst _ _ ≫ (emptyLeftIsospectralPairIso S hn).hom :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem emptyLeftOrderedNativeMatchingIso_hom_snd [IsReduced S] :
    (emptyLeftOrderedNativeMatchingIso S hn).hom ≫ pullback.snd o o =
      pullback.snd _ _ ≫ (isospectralLengthIso S (Nat.zero_add n) hL hn).hom :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem emptyRightOrderedNativeMatchingIso_hom_fst [IsReduced S] :
    (emptyRightOrderedNativeMatchingIso S hn).hom ≫ pullback.fst o o =
      pullback.fst _ _ ≫ (emptyRightIsospectralPairIso S hn).hom :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem emptyRightOrderedNativeMatchingIso_hom_snd [IsReduced S] :
    (emptyRightOrderedNativeMatchingIso S hn).hom ≫ pullback.snd o o = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

private theorem isospectralLengthIso_hom_toHilbert {a b : ℕ} (h : a = b) (ha : 0 < a) (hb : 0 < b) :
    (isospectralLengthIso S h ha hb).hom ≫ isospectralToHilbert S hb ≫ (positiveHilbertIso S hb).hom =
      isospectralToHilbert S ha ≫ (positiveHilbertIso S ha).hom ≫
        eqToHom (congrArg (hilbertScheme S) h) := by
  subst b
  change 𝟙 _ ≫ isospectralToHilbert S ha ≫ (positiveHilbertIso S ha).hom =
    isospectralToHilbert S ha ≫ (positiveHilbertIso S ha).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The normalized positive Hilbert pair expressed in the all-length Hilbert notation. -/
def emptyInputHilbertAmbientComparison : emptyInputGraphAmbient S hn ≅
    pullback (hilbertToBase S n) (hilbertToBase S n) :=
  asIso (pullback.map (ferrersToBase S hn) (ferrersToBase S hn) (hilbertToBase S n) (hilbertToBase S n)
    (positiveHilbertIso S hn).hom (positiveHilbertIso S hn).hom (𝟙 _)
    ((Category.comp_id _).trans (positiveHilbertIso_hom_toBase S hn).symm)
    ((Category.comp_id _).trans (positiveHilbertIso_hom_toBase S hn).symm))

omit [Algebra ℚ S] in
@[reassoc]
private theorem emptyInputHilbertAmbientComparison_hom_fst :
    (emptyInputHilbertAmbientComparison S hn).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (positiveHilbertIso S hn).hom :=
  pullback.lift_fst _ _ _

omit [Algebra ℚ S] in
@[reassoc]
private theorem emptyInputHilbertAmbientComparison_hom_snd :
    (emptyInputHilbertAmbientComparison S hn).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (positiveHilbertIso S hn).hom :=
  pullback.lift_snd _ _ _

private def emptyLeftIsospectralPairToHilbert : emptyLeftIsospectralPair S hn ⟶ hilbertInputPair S 0 n :=
  pullback.map z s (hilbertToBase S 0) (hilbertToBase S n) z
    (isospectralToHilbert S hn ≫ (positiveHilbertIso S hn).hom) (𝟙 _) rfl (by
      rw [Category.comp_id, Category.assoc, positiveHilbertIso_hom_toBase])

private def emptyRightIsospectralPairToHilbert : emptyRightIsospectralPair S hn ⟶ hilbertInputPair S n 0 :=
  pullback.map s z (hilbertToBase S n) (hilbertToBase S 0)
    (isospectralToHilbert S hn ≫ (positiveHilbertIso S hn).hom) z (𝟙 _) (by
      rw [Category.comp_id, Category.assoc, positiveHilbertIso_hom_toBase]) rfl

private theorem emptyLeftIsospectralPairToHilbert_toBase :
    emptyLeftIsospectralPairToHilbert S hn ≫ hilbertInputPairToBase S 0 n =
      pullback.fst z s ≫ z := by
  change emptyLeftIsospectralPairToHilbert S hn ≫
    pullback.fst (hilbertToBase S 0) (hilbertToBase S n) ≫ 𝟙 _ = pullback.fst z s ≫ z
  rw [Category.comp_id]
  exact pullback.lift_fst _ _ _

private theorem emptyRightIsospectralPairToHilbert_toBase :
    emptyRightIsospectralPairToHilbert S hn ≫ hilbertInputPairToBase S n 0 =
      pullback.fst s z ≫ s := by
  have h : emptyRightIsospectralPairToHilbert S hn ≫ pullback.fst (hilbertToBase S n) (hilbertToBase S 0) =
      pullback.fst s z ≫ isospectralToHilbert S hn ≫ (positiveHilbertIso S hn).hom :=
    pullback.lift_fst _ _ _
  change emptyRightIsospectralPairToHilbert S hn ≫
    pullback.fst (hilbertToBase S n) (hilbertToBase S 0) ≫ hilbertToBase S n = _
  rw [← Category.assoc, h, Category.assoc, Category.assoc, positiveHilbertIso_hom_toBase]

private theorem emptyLeftIsospectralPairToHilbert_normalize [IsReduced S] :
    emptyLeftIsospectralPairToHilbert S hn ≫ (emptyLeftInputIso S n).hom =
      (emptyLeftIsospectralPairIso S hn).hom ≫ isospectralToHilbert S hn ≫ (positiveHilbertIso S hn).hom :=
  pullback.lift_snd _ _ _

private theorem emptyRightIsospectralPairToHilbert_normalize [IsReduced S] :
    emptyRightIsospectralPairToHilbert S hn ≫ (emptyRightInputIso S n).hom =
      (emptyRightIsospectralPairIso S hn).hom ≫ isospectralToHilbert S hn ≫ (positiveHilbertIso S hn).hom :=
  pullback.lift_fst _ _ _

private theorem matchingNative_over_base {X Y A B O T : Scheme.{u}} (x : X ⟶ A) (y : Y ⟶ B)
    (f : A ⟶ T) (g : B ⟶ T) (v : O ⟶ T) (l : X ⟶ O) (r : Y ⟶ O)
    (hl : x ≫ f = l ≫ v) (hr : y ≫ g = r ≫ v) :
    (pullback.fst l r ≫ x) ≫ f = (pullback.snd l r ≫ y) ≫ g := by
  calc
    _ = (pullback.fst l r ≫ l) ≫ v := by simp only [Category.assoc, hl]
    _ = (pullback.snd l r ≫ r) ≫ v :=
      congrArg (fun k ↦ k ≫ v) (pullback.condition (f := l) (g := r))
    _ = _ := by simp only [Category.assoc, hr]

/-- Forget the order of each actual matching family with empty left input. -/
def emptyLeftOrderedNativeMatchingToHilbertAmbient :
    emptyLeftOrderedNativeMatching S hn ⟶ hilbertTriple S 0 n (0 + n) := by
  let l := emptyLeftIsospectralPairAppend S hn
  let r := isospectralToOrderedPoints S hL
  let x := emptyLeftIsospectralPairToHilbert S hn
  let y := isospectralToHilbert S hL ≫ (positiveHilbertIso S hL).hom
  refine pullback.lift (pullback.fst l r ≫ x) (pullback.snd l r ≫ y) ?_
  refine matchingNative_over_base x y (hilbertInputPairToBase S 0 n) (hilbertToBase S (0 + n))
    (orderedPointToBase S (0 + n)) l r ?_ ?_
  · exact (emptyLeftIsospectralPairToHilbert_toBase S hn).trans
      (orderedPairAppendOverBase_toBase S z s _ _ _ _).symm
  · calc
      _ = isospectralToBase S hL := (Category.assoc _ _ _).trans
        (congrArg (isospectralToHilbert S hL ≫ ·) (positiveHilbertIso_hom_toBase S hL))
      _ = _ := (isospectralToOrderedPoints_comp_toBase S hL).symm

/-- Forget the order of each actual matching family with empty right input. -/
def emptyRightOrderedNativeMatchingToHilbertAmbient :
    emptyRightOrderedNativeMatching S hn ⟶ hilbertTriple S n 0 n := by
  let l := emptyRightIsospectralPairAppend S hn
  let x := emptyRightIsospectralPairToHilbert S hn
  let y := isospectralToHilbert S hn ≫ (positiveHilbertIso S hn).hom
  refine pullback.lift (pullback.fst l o ≫ x) (pullback.snd l o ≫ y) ?_
  refine matchingNative_over_base x y (hilbertInputPairToBase S n 0) (hilbertToBase S n)
    (orderedPointToBase S n) l o ?_ ?_
  · exact (emptyRightIsospectralPairToHilbert_toBase S hn).trans
      (orderedPairAppendOverBase_toBase S s z _ _ _ _).symm
  · calc
      _ = isospectralToBase S hn := (Category.assoc _ _ _).trans
        (congrArg (isospectralToHilbert S hn ≫ ·) (positiveHilbertIso_hom_toBase S hn))
      _ = _ := (isospectralToOrderedPoints_comp_toBase S hn).symm

@[reassoc]
private theorem emptyLeftOrderedNativeMatchingToHilbertAmbient_fst :
    emptyLeftOrderedNativeMatchingToHilbertAmbient S hn ≫
      pullback.fst (hilbertInputPairToBase S 0 n) (hilbertToBase S (0 + n)) =
      pullback.fst _ _ ≫ emptyLeftIsospectralPairToHilbert S hn :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem emptyLeftOrderedNativeMatchingToHilbertAmbient_snd :
    emptyLeftOrderedNativeMatchingToHilbertAmbient S hn ≫
      pullback.snd (hilbertInputPairToBase S 0 n) (hilbertToBase S (0 + n)) =
      pullback.snd _ _ ≫ isospectralToHilbert S hL ≫ (positiveHilbertIso S hL).hom :=
  pullback.lift_snd _ _ _

@[reassoc]
private theorem emptyRightOrderedNativeMatchingToHilbertAmbient_fst :
    emptyRightOrderedNativeMatchingToHilbertAmbient S hn ≫
      pullback.fst (hilbertInputPairToBase S n 0) (hilbertToBase S n) =
      pullback.fst _ _ ≫ emptyRightIsospectralPairToHilbert S hn :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem emptyRightOrderedNativeMatchingToHilbertAmbient_snd :
    emptyRightOrderedNativeMatchingToHilbertAmbient S hn ≫
      pullback.snd (hilbertInputPairToBase S n 0) (hilbertToBase S n) =
      pullback.snd _ _ ≫ isospectralToHilbert S hn ≫ (positiveHilbertIso S hn).hom :=
  pullback.lift_snd _ _ _

/-- Forgetting labels commutes with removing the empty left factor. -/
theorem emptyLeftOrderedNativeMatchingToHilbertAmbient_normalize [IsReduced S] :
    emptyLeftOrderedNativeMatchingToHilbertAmbient S hn ≫ (emptyLeftHilbertAmbientIso S n).hom =
      (emptyLeftOrderedNativeMatchingIso S hn).hom ≫ emptyInputOrderedMatchingToAmbient S hn ≫
        (emptyInputHilbertAmbientComparison S hn).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, emptyLeftHilbertAmbientIso_hom_fst,
      emptyInputHilbertAmbientComparison_hom_fst,
      emptyInputOrderedMatchingToAmbient_fst_assoc, emptyLeftOrderedNativeMatchingIso_hom_fst_assoc]
    change emptyLeftOrderedNativeMatchingToHilbertAmbient S hn ≫
      pullback.fst (hilbertInputPairToBase S 0 n) (hilbertToBase S (0 + n)) ≫ (emptyLeftInputIso S n).hom = _
    rw [emptyLeftOrderedNativeMatchingToHilbertAmbient_fst_assoc]
    exact congrArg (pullback.fst (emptyLeftIsospectralPairAppend S hn) (isospectralToOrderedPoints S hL) ≫ ·)
      (emptyLeftIsospectralPairToHilbert_normalize S hn)
  · simp only [Category.assoc, emptyLeftHilbertAmbientIso_hom_snd,
      emptyInputHilbertAmbientComparison_hom_snd,
      emptyInputOrderedMatchingToAmbient_snd_assoc, emptyLeftOrderedNativeMatchingIso_hom_snd_assoc]
    change emptyLeftOrderedNativeMatchingToHilbertAmbient S hn ≫
      pullback.snd (hilbertInputPairToBase S 0 n) (hilbertToBase S (0 + n)) ≫
        eqToHom (congrArg (hilbertScheme S) (Nat.zero_add n)) = _
    rw [emptyLeftOrderedNativeMatchingToHilbertAmbient_snd_assoc]
    exact congrArg (pullback.snd (emptyLeftIsospectralPairAppend S hn) (isospectralToOrderedPoints S hL) ≫ ·)
      (isospectralLengthIso_hom_toHilbert S (Nat.zero_add n) hL hn).symm

/-- Forgetting labels commutes with removing the empty right factor. -/
theorem emptyRightOrderedNativeMatchingToHilbertAmbient_normalize [IsReduced S] :
    emptyRightOrderedNativeMatchingToHilbertAmbient S hn ≫ (emptyRightHilbertAmbientIso S n).hom =
      (emptyRightOrderedNativeMatchingIso S hn).hom ≫ emptyInputOrderedMatchingToAmbient S hn ≫
        (emptyInputHilbertAmbientComparison S hn).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, emptyRightHilbertAmbientIso_hom_fst,
      emptyInputHilbertAmbientComparison_hom_fst,
      emptyInputOrderedMatchingToAmbient_fst_assoc, emptyRightOrderedNativeMatchingIso_hom_fst_assoc]
    change emptyRightOrderedNativeMatchingToHilbertAmbient S hn ≫
      pullback.fst (hilbertInputPairToBase S n 0) (hilbertToBase S n) ≫ (emptyRightInputIso S n).hom = _
    rw [emptyRightOrderedNativeMatchingToHilbertAmbient_fst_assoc]
    exact congrArg (pullback.fst (emptyRightIsospectralPairAppend S hn) o ≫ ·)
      (emptyRightIsospectralPairToHilbert_normalize S hn)
  · simp only [Category.assoc, emptyRightHilbertAmbientIso_hom_snd,
      emptyInputHilbertAmbientComparison_hom_snd,
      emptyInputOrderedMatchingToAmbient_snd_assoc, emptyRightOrderedNativeMatchingIso_hom_snd_assoc]
    change emptyRightOrderedNativeMatchingToHilbertAmbient S hn ≫
      pullback.snd (hilbertInputPairToBase S n 0) (hilbertToBase S n) = _
    exact emptyRightOrderedNativeMatchingToHilbertAmbient_snd S hn

end SingleInput

section BothEmpty

variable (S : Type u) [CommRing S]

local notation "q" => isospectralToHilbertZero S
local notation "o" => isospectralToOrderedPointsZero S

private theorem orderedPointToBase_empty_isIso : IsIso (orderedPointToBase S 0) := by
  change IsIso (Spec.map (MvPolynomial.isEmptyRingEquiv S (OrderedLabel.{u} 0 × Bool)).symm.toCommRingCatIso.hom)
  infer_instance

private theorem isospectralToOrderedPointsZero_empty_isIso [IsReduced S] : IsIso o := by
  let : IsIso (orderedPointToBase S 0) := orderedPointToBase_empty_isIso S
  let : IsIso (o ≫ orderedPointToBase S 0) := by
    rw [isospectralToOrderedPointsZero_over_base]
    infer_instance
  exact IsIso.of_isIso_comp_right o (orderedPointToBase S 0)

/-- The two actual length-zero isospectral schemes over the coefficient base. -/
abbrev emptyBothIsospectralPair : Scheme.{u} := pullback q q

/-- The actual append of the two empty ordered blocks. -/
def emptyBothIsospectralPairAppend : emptyBothIsospectralPair S ⟶ orderedPointSpace S 0 :=
  orderedPairAppendOverBase S q q o o (isospectralToOrderedPointsZero_over_base S)
    (isospectralToOrderedPointsZero_over_base S)

/-- Matching the two empty ordered inputs with their empty ordered output. -/
abbrev emptyBothOrderedNativeMatching : Scheme.{u} := pullback (emptyBothIsospectralPairAppend S) o

/-- The actual scheme of three empty ordered families is the base scheme. -/
def emptyBothOrderedNativeMatchingIso [IsReduced S] :
    emptyBothOrderedNativeMatching S ≅ Spec (CommRingCat.of S) := by
  let : IsIso o := isospectralToOrderedPointsZero_empty_isIso S
  let : IsIso (pullback.fst (emptyBothIsospectralPairAppend S) o) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  let : IsIso (pullback.fst q q) := (IsPullback.of_hasPullback q q).isIso_fst_of_isIso
  exact asIso (pullback.fst (emptyBothIsospectralPairAppend S) o) ≪≫ asIso (pullback.fst q q) ≪≫
    isospectralHilbertSchemeZeroIso S

private def emptyBothIsospectralPairToHilbert : emptyBothIsospectralPair S ⟶ hilbertInputPair S 0 0 :=
  pullback.map q q (hilbertToBase S 0) (hilbertToBase S 0) q q (𝟙 _) (by rfl) (by rfl)

@[reassoc]
private theorem emptyBothIsospectralPairToHilbert_fst :
    emptyBothIsospectralPairToHilbert S ≫ pullback.fst (hilbertToBase S 0) (hilbertToBase S 0) =
      pullback.fst q q ≫ q :=
  pullback.lift_fst _ _ _

private theorem emptyBothMatching_over_base :
    (pullback.fst (emptyBothIsospectralPairAppend S) o ≫ emptyBothIsospectralPairToHilbert S) ≫
      hilbertInputPairToBase S 0 0 =
    (pullback.snd (emptyBothIsospectralPairAppend S) o ≫ q) ≫ hilbertToBase S 0 := by
  let l := pullback.fst (emptyBothIsospectralPairAppend S) o
  let r := pullback.snd (emptyBothIsospectralPairAppend S) o
  have h : emptyBothIsospectralPairAppend S ≫ orderedPointToBase S 0 = pullback.fst q q ≫ q :=
    orderedPairAppendOverBase_toBase S q q o o (isospectralToOrderedPointsZero_over_base S)
      (isospectralToOrderedPointsZero_over_base S)
  calc
    _ = (l ≫ emptyBothIsospectralPairAppend S) ≫ orderedPointToBase S 0 := by
      change (l ≫ emptyBothIsospectralPairToHilbert S) ≫ pullback.fst _ _ ≫ 𝟙 _ = _
      rw [Category.comp_id, Category.assoc, emptyBothIsospectralPairToHilbert_fst, Category.assoc, h]
    _ = (r ≫ o) ≫ orderedPointToBase S 0 :=
      congrArg (fun f ↦ f ≫ orderedPointToBase S 0)
        (pullback.condition (f := emptyBothIsospectralPairAppend S) (g := o))
    _ = _ := by
      change (r ≫ o) ≫ orderedPointToBase S 0 = (r ≫ q) ≫ 𝟙 _
      rw [Category.assoc, isospectralToOrderedPointsZero_over_base, Category.comp_id]

/-- The actual map forgetting the ordered labels of an empty matching. -/
def emptyBothMatchingToHilbertAmbient : emptyBothOrderedNativeMatching S ⟶ hilbertTriple S 0 0 0 :=
  pullback.lift
    (pullback.fst (emptyBothIsospectralPairAppend S) o ≫ emptyBothIsospectralPairToHilbert S)
    (pullback.snd (emptyBothIsospectralPairAppend S) o ≫ q) (emptyBothMatching_over_base S)

/-- The ambient product of the three zero-length Hilbert schemes is the base. -/
def emptyBothHilbertAmbientIso : hilbertTriple S 0 0 0 ≅ Spec (CommRingCat.of S) := by
  let : IsIso (pullback.fst (hilbertToBase S 0) (hilbertToBase S 0)) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  exact emptyRightHilbertAmbientIso S 0 ≪≫ asIso (pullback.fst (hilbertToBase S 0) (hilbertToBase S 0))

theorem emptyBothMatchingToHilbertAmbient_comp [IsReduced S] :
    emptyBothMatchingToHilbertAmbient S ≫ (emptyBothHilbertAmbientIso S).hom =
      (emptyBothOrderedNativeMatchingIso S).hom := by
  have hf : emptyBothMatchingToHilbertAmbient S ≫
      pullback.fst (hilbertInputPairToBase S 0 0) (hilbertToBase S 0) =
      pullback.fst (emptyBothIsospectralPairAppend S) o ≫ emptyBothIsospectralPairToHilbert S :=
    pullback.lift_fst _ _ _
  let f := hilbertToBase S 0
  let l := pullback.fst (emptyBothIsospectralPairAppend S) o
  calc
    _ = emptyBothMatchingToHilbertAmbient S ≫
        ((emptyRightHilbertAmbientIso S 0).hom ≫ pullback.fst f f) := rfl
    _ = (emptyBothMatchingToHilbertAmbient S ≫ pullback.fst (hilbertInputPairToBase S 0 0) f) ≫
        (emptyRightInputIso S 0).hom := by
      rw [emptyRightHilbertAmbientIso_hom_fst, Category.assoc]
      rfl
    _ = l ≫ (pullback.fst q q ≫ q) := by
      rw [hf, Category.assoc]
      exact congrArg (l ≫ ·) (emptyBothIsospectralPairToHilbert_fst S)
    _ = _ := by
      simp only [emptyBothOrderedNativeMatchingIso, Iso.trans_hom, asIso_hom,
        isospectralHilbertSchemeZeroIso_hom]
      rfl

instance [IsReduced S] : IsIso (emptyBothMatchingToHilbertAmbient S) := by
  let : IsIso (emptyBothMatchingToHilbertAmbient S ≫ (emptyBothHilbertAmbientIso S).hom) := by
    rw [emptyBothMatchingToHilbertAmbient_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (emptyBothHilbertAmbientIso S).hom

/-- The full schematic graph inclusion is an isomorphism in bidegree `(0,0)`. -/
theorem emptyBothGraphClosure_isIso (K : Type u) [Field K] :
    IsIso (hilbertUnionGraphMap K 0 0).imageι := by
  let : IsIso ((hilbertUnionGraphMap K 0 0).imageι ≫ (emptyRightHilbertAmbientIso K 0).hom) := by
    rw [emptyRightHilbertGraphClosureIso_hom_diagonal]
    change IsIso ((emptyRightHilbertGraphClosureIso K 0).hom ≫
      pullback.diagonal (𝟙 (Spec (CommRingCat.of K))))
    infer_instance
  exact IsIso.of_isIso_comp_right _ (emptyRightHilbertAmbientIso K 0).hom

private abbrev EmptyBlockPerm : Type u := Equiv.Perm (OrderedLabel.{u} 0) × Equiv.Perm (OrderedLabel.{u} 0)
local notation "B" => hilbertTriple S 0 0 0

/-- The structure module of the actual empty matching, pushed to its native ambient. -/
abbrev emptyBothMatchingModule : (B).Modules :=
  (Scheme.Modules.pushforward (emptyBothMatchingToHilbertAmbient S)).obj
    (SheafOfModules.unit (emptyBothOrderedNativeMatching S).ringCatSheaf)

private def emptyBothMatchingRelabel (_g : EmptyBlockPerm.{u}) : End (emptyBothMatchingModule S) :=
  End.of (𝟙 _)

private def emptyBothSignCharacter (g : EmptyBlockPerm.{u}) : ℤ :=
  (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.2 : ℤ)

private theorem emptyBothSignCharacter_eq_one (g : EmptyBlockPerm.{u}) : emptyBothSignCharacter g = 1 := by
  have h₁ : g.1 = 1 := Equiv.ext (fun i ↦ isEmptyElim i)
  have h₂ : g.2 = 1 := Equiv.ext (fun i ↦ isEmptyElim i)
  simp [emptyBothSignCharacter, h₁, h₂]

/-- The sign eigensheaf of the native matching with both inputs empty. -/
abbrev emptyBothMatchingSignSheaf : (B).Modules :=
  schemeModuleSignEigensheaf (emptyBothMatchingRelabel S) emptyBothSignCharacter

private def emptyBothMatchingSignIso : emptyBothMatchingSignSheaf S ≅ emptyBothMatchingModule S where
  hom := schemeModuleSignEigensheafι (emptyBothMatchingRelabel S) emptyBothSignCharacter
  inv := schemeModuleSignEigensheafLift (emptyBothMatchingRelabel S) emptyBothSignCharacter (𝟙 _) (by
    intro g
    simp [emptyBothMatchingRelabel, emptyBothSignCharacter_eq_one])
  hom_inv_id := by
    apply (cancel_mono (schemeModuleSignEigensheafι (emptyBothMatchingRelabel S) emptyBothSignCharacter)).mp
    simp [Category.assoc]
  inv_hom_id := schemeModuleSignEigensheafLift_ι _ _ _ _

private def unitPushforwardOfIso {X Y : Scheme.{u}} (p : X ⟶ Y) [IsIso p] :
    SheafOfModules.unit Y.ringCatSheaf ≅ (Scheme.Modules.pushforward p).obj
      (SheafOfModules.unit X.ringCatSheaf) := by
  let a : SheafOfModules.unit Y.ringCatSheaf ⟶ (Scheme.Modules.pushforward p).obj
      (SheafOfModules.unit X.ringCatSheaf) :=
    SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom
  have : IsIso a := Scheme.Modules.Hom.isIso_iff_isIso_app.mpr (fun U ↦ by
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso (p.app U)))
  exact asIso a

/-- The empty matching sign sheaf is canonically the unit structure module. -/
def emptyBothMatchingSignSheafUnitIso [IsReduced S] :
    emptyBothMatchingSignSheaf S ≅ SheafOfModules.unit (B).ringCatSheaf :=
  emptyBothMatchingSignIso S ≪≫ (unitPushforwardOfIso (emptyBothMatchingToHilbertAmbient S)).symm

local notation "v" => pullback.fst (hilbertInputPairToBase S 0 0) (hilbertToBase S 0)

/-- The actual ordered input product pulled back to the full empty Hilbert ambient. -/
abbrev emptyBothOrderedInputsOverHilbertAmbient : Scheme.{u} :=
  pullback (emptyBothIsospectralPairToHilbert S) (v)

/-- Forget the ordered input data in bidegree `(0,0)`. -/
abbrev emptyBothOrderedInputsToHilbertAmbient : emptyBothOrderedInputsOverHilbertAmbient S ⟶ B :=
  pullback.snd (emptyBothIsospectralPairToHilbert S) (v)

instance [IsReduced S] : IsIso (emptyBothOrderedInputsToHilbertAmbient S) := by
  let : IsIso (emptyBothIsospectralPairToHilbert S) := by
    unfold emptyBothIsospectralPairToHilbert
    infer_instance
  exact (IsPullback.of_hasPullback _ _).isIso_snd_of_isIso

/-- The actual empty matching forgets the output ordering over the native input product. -/
def emptyBothMatchingToOrderedInputs : emptyBothOrderedNativeMatching S ⟶ emptyBothOrderedInputsOverHilbertAmbient S :=
  pullback.lift (pullback.fst (emptyBothIsospectralPairAppend S) o) (emptyBothMatchingToHilbertAmbient S)
    (pullback.lift_fst _ _ _).symm

@[reassoc]
theorem emptyBothMatchingToOrderedInputs_toAmbient :
    emptyBothMatchingToOrderedInputs S ≫ emptyBothOrderedInputsToHilbertAmbient S =
      emptyBothMatchingToHilbertAmbient S :=
  pullback.lift_snd _ _ _

/-- Direct image of the actual empty ordered inputs over the native ambient. -/
abbrev emptyBothOrderedInputModule : (B).Modules :=
  (Scheme.Modules.pushforward (emptyBothOrderedInputsToHilbertAmbient S)).obj
    (SheafOfModules.unit (emptyBothOrderedInputsOverHilbertAmbient S).ringCatSheaf)

private def emptyBothInputRelabel (_g : EmptyBlockPerm.{u}) : End (emptyBothOrderedInputModule S) :=
  End.of (𝟙 _)

/-- The sign eigensheaf of the two actual empty ordered inputs. -/
abbrev emptyBothOrderedInputSignSheaf : (B).Modules :=
  schemeModuleSignEigensheaf (emptyBothInputRelabel S) emptyBothSignCharacter

private def emptyBothInputSignIso : emptyBothOrderedInputSignSheaf S ≅ emptyBothOrderedInputModule S where
  hom := schemeModuleSignEigensheafι (emptyBothInputRelabel S) emptyBothSignCharacter
  inv := schemeModuleSignEigensheafLift (emptyBothInputRelabel S) emptyBothSignCharacter (𝟙 _) (by
    intro g
    simp [emptyBothInputRelabel, emptyBothSignCharacter_eq_one])
  hom_inv_id := by
    apply (cancel_mono (schemeModuleSignEigensheafι (emptyBothInputRelabel S) emptyBothSignCharacter)).mp
    simp [Category.assoc]
  inv_hom_id := schemeModuleSignEigensheafLift_ι _ _ _ _

/-- The two empty ordered inputs give the unit sign module on their ambient. -/
def emptyBothOrderedInputSignSheafUnitIso [IsReduced S] :
    emptyBothOrderedInputSignSheaf S ≅ SheafOfModules.unit (B).ringCatSheaf :=
  emptyBothInputSignIso S ≪≫ (unitPushforwardOfIso (emptyBothOrderedInputsToHilbertAmbient S)).symm

private def emptyBothOrderedRestriction : emptyBothOrderedInputModule S ⟶ emptyBothMatchingModule S :=
  structurePushforwardMapOver (emptyBothMatchingToOrderedInputs S) (emptyBothMatchingToOrderedInputs_toAmbient S)

/-- Restrict actual signed sections from the two empty inputs to their matching. -/
def emptyBothOrderedSignRestriction : emptyBothOrderedInputSignSheaf S ⟶ emptyBothMatchingSignSheaf S :=
  schemeModuleSignEigensheafMap (emptyBothInputRelabel S) (emptyBothMatchingRelabel S) emptyBothSignCharacter
    (emptyBothOrderedRestriction S) (by intro g; simp [emptyBothInputRelabel, emptyBothMatchingRelabel])

private theorem unitToPushforward_structureMapOver {X Y Z : Scheme.{u}} {p : Y ⟶ X} {target : Z ⟶ X}
    (f : Z ⟶ Y) (h : f ≫ p = target) :
    SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom ≫ structurePushforwardMapOver f h =
      SheafOfModules.unitToPushforwardObjUnit target.toRingCatSheafHom := by
  subst target
  refine Scheme.Modules.hom_ext (X := X) _ _ ?_
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  change (structurePushforwardMapOver f rfl).app U (p.app U x) = (f ≫ p).app U x
  rw [structurePushforwardMapOver_app]
  have hc := Scheme.Hom.comp_appLE f p U ((f ≫ p) ⁻¹ᵁ U) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at hc
  exact (congrArg (fun k : Γ(X, U) ⟶ Γ(Z, (f ≫ p) ⁻¹ᵁ U) ↦ k x) hc).symm

/-- The actual empty sign restriction becomes the identity in the unit coordinates. -/
theorem emptyBothOrderedSignRestriction_unit [IsReduced S] :
    emptyBothOrderedSignRestriction S ≫ (emptyBothMatchingSignSheafUnitIso S).hom =
      (emptyBothOrderedInputSignSheafUnitIso S).hom := by
  let i := unitPushforwardOfIso (emptyBothOrderedInputsToHilbertAmbient S)
  let j := unitPushforwardOfIso (emptyBothMatchingToHilbertAmbient S)
  let r := emptyBothOrderedRestriction S
  have hu : i.hom ≫ r = j.hom :=
    unitToPushforward_structureMapOver (emptyBothMatchingToOrderedInputs S) (emptyBothMatchingToOrderedInputs_toAmbient S)
  apply (cancel_mono j.hom).mp
  change (emptyBothOrderedSignRestriction S ≫ ((emptyBothMatchingSignIso S).hom ≫ j.inv)) ≫ j.hom =
    ((emptyBothInputSignIso S).hom ≫ i.inv) ≫ j.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hu, Iso.inv_hom_id_assoc]
  exact schemeModuleSignEigensheafMap_ι _ _ _ _ _

end BothEmpty

end QtSelection.Geometry.Character
