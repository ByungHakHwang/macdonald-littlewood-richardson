import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedResidualCycle
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SeparatedOpen
import QtSelection.Geometry.GeometricPoints

/-!
# Compatibility over reduced bases for ordered nested cycles

Appending the residual point to the preceding labels gives the containing
cycle exactly when those labels give the smaller cycle. The affine-field
calculation descends over each reduced test scheme by separatedness.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S] (k : ℕ)

local notation "N" => nestedHilbertScheme S (k + 1) ((k + 1) + 1)
local notation "p₁" => nestedHilbertFirstProjection S (k + 1) ((k + 1) + 1)
local notation "p₂" => nestedHilbertSecondProjection S (k + 1) ((k + 1) + 1)
local notation "h₁" => Nat.succ_pos k
local notation "h₂" => Nat.succ_pos (k + 1)
local notation "e" => orderedSingletonPlaneIso S
local notation "res" => nestedHilbertResidualToPlane S (k + 1)

private theorem orderedNestedAppendSquare
    {T : Scheme.{u}} (a : T ⟶ N) (p : T ⟶ orderedPointSpace S (k + 1))
    (hp : p ≫ orderedPointToBase S (k + 1) = a ≫ p₁ ≫ hilbertToBase S (k + 1)) : p ≫ orderedPointToBase S (k + 1) =
    (a ≫ res ≫ (e).inv) ≫ orderedPointToBase S 1 := by
  simp only [hp, Category.assoc, orderedSingletonPlaneIso_inv_overBase, nestedHilbertResidualToPlane_overBase]
  exact congrArg (a ≫ ·) (nestedHilbertFirstProjection_comp_base S (k + 1) ((k + 1) + 1))

/-- Append the residual label to the prescribed ordering of the smaller family. -/
def orderedNestedAppend
    {T : Scheme.{u}} (a : T ⟶ N) (p : T ⟶ orderedPointSpace S (k + 1))
    (hp : p ≫ orderedPointToBase S (k + 1) = a ≫ p₁ ≫ hilbertToBase S (k + 1)) : T ⟶ orderedPointSpace S ((k + 1) + 1) :=
  pullback.lift p (a ≫ res ≫ (e).inv) (orderedNestedAppendSquare S k a p hp) ≫
    orderedAppendMap S (k + 1) 1

@[reassoc (attr := simp)]
theorem orderedNestedAppend_firstBlock
    {T : Scheme.{u}} (a : T ⟶ N) (p : T ⟶ orderedPointSpace S (k + 1))
    (hp : p ≫ orderedPointToBase S (k + 1) = a ≫ p₁ ≫ hilbertToBase S (k + 1)) :
    orderedNestedAppend S k a p hp ≫ orderedFirstBlockMap S (k + 1) 1 = p := by
  simp only [orderedNestedAppend, Category.assoc, orderedAppendMap_comp_orderedFirstBlockMap, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem orderedNestedAppend_lastPoint
    {T : Scheme.{u}} (a : T ⟶ N) (p : T ⟶ orderedPointSpace S (k + 1))
    (hp : p ≫ orderedPointToBase S (k + 1) = a ≫ p₁ ≫ hilbertToBase S (k + 1)) :
    orderedNestedAppend S k a p hp ≫ orderedLastPointMap S (k + 1) = a ≫ res := by
  rw [← orderedSecondBlockMap_comp_orderedSingletonPlaneIso S (k + 1), orderedNestedAppend]
  simp only [Category.assoc, orderedAppendMap_comp_orderedSecondBlockMap_assoc, pullback.lift_snd_assoc,
    Iso.inv_hom_id, Category.comp_id]

@[reassoc (attr := simp)]
theorem orderedNestedAppend_overBase
    {T : Scheme.{u}} (a : T ⟶ N) (p : T ⟶ orderedPointSpace S (k + 1))
    (hp : p ≫ orderedPointToBase S (k + 1) = a ≫ p₁ ≫ hilbertToBase S (k + 1)) :
    orderedNestedAppend S k a p hp ≫ orderedPointToBase S ((k + 1) + 1) = p ≫ orderedPointToBase S (k + 1) := by
  rw [← orderedFirstBlockMap_comp_toBase S (k + 1) 1, ← Category.assoc, orderedNestedAppend_firstBlock]

/-- A larger ordering with the correct last label is recovered by appending
the residual point to its preceding block. -/
theorem orderedNestedAppend_eq_of_firstBlock_lastPoint
    {T : Scheme.{u}} (a : T ⟶ N) (p : T ⟶ orderedPointSpace S (k + 1))
    (hp : p ≫ orderedPointToBase S (k + 1) = a ≫ p₁ ≫ hilbertToBase S (k + 1)) (q : T ⟶ orderedPointSpace S ((k + 1) + 1))
    (hq₁ : q ≫ orderedFirstBlockMap S (k + 1) 1 = p)
    (hq₂ : q ≫ orderedLastPointMap S (k + 1) = a ≫ res) :
    orderedNestedAppend S k a p hp = q := by
  let : IsIso (orderedBlockSplitMap S (k + 1) 1) := (orderedAppendIso S (k + 1) 1).isIso_inv
  apply (cancel_mono (orderedBlockSplitMap S (k + 1) 1)).mp
  apply pullback.hom_ext
  · simp only [Category.assoc, orderedBlockSplitMap_fst, orderedNestedAppend_firstBlock, hq₁]
  · simp only [Category.assoc, orderedBlockSplitMap_snd]
    apply (cancel_mono (e).hom).mp
    simpa only [Category.assoc, orderedSecondBlockMap_comp_orderedSingletonPlaneIso,
      orderedNestedAppend_lastPoint] using hq₂.symm

variable [Algebra ℚ S]

/-- On a reduced test scheme, the smaller and appended larger cycle
compatibility equations are equivalent. -/
theorem orderedNestedAppend_cycleCompatibility_iff
    {T : Scheme.{u}} (a : T ⟶ N) (p : T ⟶ orderedPointSpace S (k + 1))
    (hp : p ≫ orderedPointToBase S (k + 1) = a ≫ p₁ ≫ hilbertToBase S (k + 1)) [IsReduced T] :
    (a ≫ p₂ ≫ ferrersCycleMap S h₂ = orderedNestedAppend S k a p hp ≫ orderedCycleMap S ((k + 1) + 1)) ↔
    (a ≫ p₁ ≫ ferrersCycleMap S h₁ = p ≫ orderedCycleMap S (k + 1)) := by
  have hBigBase : (a ≫ p₂ ≫ ferrersCycleMap S h₂) ≫ cycleCoefficientToBase S ((k + 1) + 1) =
      (orderedNestedAppend S k a p hp ≫ orderedCycleMap S ((k + 1) + 1)) ≫ cycleCoefficientToBase S ((k + 1) + 1) := by
    simp only [Category.assoc, ferrersCycleMap_comp_toBase, orderedCycleMap_comp_toBase,
      orderedNestedAppend_overBase]
    rw [hp, nestedHilbertFirstProjection_comp_base]
  have hSmallBase : (a ≫ p₁ ≫ ferrersCycleMap S h₁) ≫ cycleCoefficientToBase S (k + 1) =
      (p ≫ orderedCycleMap S (k + 1)) ≫ cycleCoefficientToBase S (k + 1) := by
    simpa only [Category.assoc, ferrersCycleMap_comp_toBase, orderedCycleMap_comp_toBase] using hp.symm
  have hField (x : T) :
      (geometricResiduePoint T x ≫ (a ≫ p₂ ≫ ferrersCycleMap S h₂) =
        geometricResiduePoint T x ≫ (orderedNestedAppend S k a p hp ≫ orderedCycleMap S ((k + 1) + 1))) ↔
      (geometricResiduePoint T x ≫ (a ≫ p₁ ≫ ferrersCycleMap S h₁) =
        geometricResiduePoint T x ≫ (p ≫ orderedCycleMap S (k + 1))) := by
    let L := AlgebraicClosure (T.residueField x)
    let z := geometricResiduePoint T x
    let A := z ≫ a
    let : Algebra S L := affinePointAlgebra (A ≫ p₁ ≫ hilbertToBase S (k + 1))
    have hA : A ≫ p₁ ≫ hilbertToBase S (k + 1) = Spec.algebraMap S L :=
      (affinePointAlgebra_map (A ≫ p₁ ≫ hilbertToBase S (k + 1))).symm
    have hpz : (z ≫ p) ≫ orderedPointToBase S (k + 1) = Spec.algebraMap S L := by
      rw [Category.assoc, hp]
      simpa only [A, Category.assoc] using hA
    obtain ⟨pts, hpts⟩ := exists_orderedPointOf_eq_of_over_base S (z ≫ p) hpz
    let q : OrderedLabel.{u} 1 → L × L := fun _ ↦ nestedHilbertFieldResidualPair S k A
    have hq : z ≫ (a ≫ res ≫ (e).inv) = orderedPointOf S q := by
      simpa only [A, Category.assoc] using nestedHilbertFieldResidualOrderedPoint S k A hA
    have happ : z ≫ orderedNestedAppend S k a p hp = orderedPointOf S (orderedAppend pts q) := by
      let hc : orderedPointOf S pts ≫ orderedPointToBase S (k + 1) =
          orderedPointOf S q ≫ orderedPointToBase S 1 := by simp only [orderedPointOf_comp_toBase]
      have hpair : z ≫ pullback.lift p (a ≫ res ≫ (e).inv) (orderedNestedAppendSquare S k a p hp) =
          pullback.lift (orderedPointOf S pts) (orderedPointOf S q) hc := by
        apply pullback.hom_ext
        · simpa only [Category.assoc, pullback.lift_fst] using hpts
        · simpa only [Category.assoc, pullback.lift_snd] using hq
      rw [orderedNestedAppend, ← Category.assoc, hpair, pullback_lift_orderedPoints_comp_orderedAppendMap]
    rw [← Category.assoc z (orderedNestedAppend S k a p hp), happ, ← Category.assoc z p, hpts]
    simpa only [Category.assoc, A, q] using nestedHilbertFieldResidualCycle_iff S k A hA pts
  constructor
  · intro H
    apply hom_ext_of_geometricResiduePoint (cycleCoefficientToBase S (k + 1)) hSmallBase
    intro x
    exact (hField x).mp (congrArg (geometricResiduePoint T x ≫ ·) H)
  · intro H
    apply hom_ext_of_geometricResiduePoint (cycleCoefficientToBase S ((k + 1) + 1)) hBigBase
    intro x
    exact (hField x).mpr (congrArg (geometricResiduePoint T x ≫ ·) H)

end QtSelection.Geometry.MonomialChart.Atlas
