import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Lift
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedUnion
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.GlobalCycle

/-!
# The forward ordered union on schemes

On the inverse image of the Hilbert disjoint locus the Hilbert union and
the append map on ordered coordinates give the same cycle. They define a
map to the geometric isospectral Hilbert scheme from any reduced source
over the open, in particular from the reduction of the open itself.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ}

/-- The isospectral scheme is over the same coefficient base as the Hilbert scheme. -/
abbrev isospectralToBase (hn : 0 < n) :
    isospectralHilbertScheme S hn ⟶ Spec (CommRingCat.of S) :=
  isospectralToHilbert S hn ≫ ferrersToBase S hn

@[reassoc (attr := simp)]
theorem isospectralToOrderedPoints_comp_toBase (hn : 0 < n) :
    isospectralToOrderedPoints S hn ≫ orderedPointToBase S n = isospectralToBase S hn := by
  rw [← orderedCycleMap_comp_toBase, ← Category.assoc, ← isospectralToHilbert_comp_ferrersCycleMap,
    Category.assoc, ferrersCycleMap_comp_toBase]

variable (hn : 0 < n) (hm : 0 < m)

/-- The relative product of the two isospectral schemes. -/
abbrev isospectralPair : Scheme.{u} :=
  pullback (isospectralToBase S hn) (isospectralToBase S hm)

/-- Forget both ordered lists, retaining their two Hilbert points. -/
def isospectralPairToHilbert : isospectralPair S hn hm ⟶ inputPair S hn hm :=
  pullback.lift (pullback.fst _ _ ≫ isospectralToHilbert S hn)
    (pullback.snd _ _ ≫ isospectralToHilbert S hm) (by
      simp only [Category.assoc]
      exact pullback.condition)

@[reassoc (attr := simp)]
theorem isospectralPairToHilbert_fst :
    isospectralPairToHilbert S hn hm ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ isospectralToHilbert S hn :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem isospectralPairToHilbert_snd :
    isospectralPairToHilbert S hn hm ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ isospectralToHilbert S hm :=
  pullback.lift_snd _ _ _

/-- The two ordered point lists of a pair of isospectral points. -/
def isospectralPairToOrderedPoints : isospectralPair S hn hm ⟶ orderedPointPair S n m :=
  pullback.lift (pullback.fst _ _ ≫ isospectralToOrderedPoints S hn)
    (pullback.snd _ _ ≫ isospectralToOrderedPoints S hm) (by
      let a := pullback.fst (isospectralToBase S hn) (isospectralToBase S hm)
      let b := pullback.snd (isospectralToBase S hn) (isospectralToBase S hm)
      calc
        _ = a ≫ (isospectralToOrderedPoints S hn ≫ orderedPointToBase S n) := Category.assoc ..
        _ = a ≫ isospectralToBase S hn :=
          congrArg (a ≫ ·) (isospectralToOrderedPoints_comp_toBase S hn)
        _ = b ≫ isospectralToBase S hm := pullback.condition
        _ = b ≫ (isospectralToOrderedPoints S hm ≫ orderedPointToBase S m) :=
          congrArg (b ≫ ·) (isospectralToOrderedPoints_comp_toBase S hm).symm
        _ = _ := (Category.assoc ..).symm)

@[reassoc (attr := simp)]
theorem isospectralPairToOrderedPoints_fst :
    isospectralPairToOrderedPoints S hn hm ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ isospectralToOrderedPoints S hn :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem isospectralPairToOrderedPoints_snd :
    isospectralPairToOrderedPoints S hn hm ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ isospectralToOrderedPoints S hm :=
  pullback.lift_snd _ _ _

theorem isospectralPair_cycles_eq :
    isospectralPairToHilbert S hn hm ≫ inputCyclePair S hn hm =
      isospectralPairToOrderedPoints S hn hm ≫ orderedInputCycles S n m := by
  apply pullback.hom_ext
  · simp only [Category.assoc, inputCyclePair_fst, orderedInputCycles_fst,
      isospectralPairToHilbert_fst_assoc, isospectralPairToOrderedPoints_fst_assoc]
    simpa only [Category.assoc] using
      congrArg (pullback.fst (isospectralToBase S hn) (isospectralToBase S hm) ≫ ·)
        (isospectralToHilbert_comp_ferrersCycleMap S hn)
  · simp only [Category.assoc, inputCyclePair_snd, orderedInputCycles_snd,
      isospectralPairToHilbert_snd_assoc, isospectralPairToOrderedPoints_snd_assoc]
    simpa only [Category.assoc] using
      congrArg (pullback.snd (isospectralToBase S hn) (isospectralToBase S hm) ≫ ·)
        (isospectralToHilbert_comp_ferrersCycleMap S hm)

/-- The open of ordered input pairs whose Hilbert families are disjoint. -/
abbrev isospectralPairDisjointOpen : (isospectralPair S hn hm).Opens :=
  isospectralPairToHilbert S hn hm ⁻¹ᵁ disjointPairOpen S hn hm

/-- The map of the disjoint open to the disjoint locus of the Hilbert product. -/
def isospectralPairDisjointToHilbertOpen :
    (isospectralPairDisjointOpen S hn hm : Scheme) ⟶ (disjointPairOpen S hn hm : Scheme) :=
  (isospectralPairToHilbert S hn hm).resLE _ _ le_rfl

@[reassoc (attr := simp)]
theorem isospectralPairDisjointToHilbertOpen_comp_ι :
    isospectralPairDisjointToHilbertOpen S hn hm ≫ (disjointPairOpen S hn hm).ι =
      (isospectralPairDisjointOpen S hn hm).ι ≫ isospectralPairToHilbert S hn hm :=
  Scheme.Hom.resLE_comp_ι _ _

/-- Unite the disjoint Hilbert families on the input open. -/
def isospectralPairUnionHilbertMap (h : 0 < n + m) :
    (isospectralPairDisjointOpen S hn hm : Scheme) ⟶ ferrersScheme S h :=
  isospectralPairDisjointToHilbertOpen S hn hm ≫ globalUnionToFerrers S hn hm h

/-- Append the two lists of labels on the same input open. -/
def isospectralPairUnionOrderedMap :
    (isospectralPairDisjointOpen S hn hm : Scheme) ⟶ orderedPointSpace S (n + m) :=
  (isospectralPairDisjointOpen S hn hm).ι ≫
    isospectralPairToOrderedPoints S hn hm ≫ orderedAppendMap S n m

/-- The two union constructions over the input open give the same cycle map. -/
@[reassoc]
theorem isospectralPairUnion_compatible (h : 0 < n + m) :
    isospectralPairUnionHilbertMap S hn hm h ≫ ferrersCycleMap S h =
      isospectralPairUnionOrderedMap S hn hm ≫ orderedCycleMap S (n + m) := by
  let U := isospectralPairDisjointOpen S hn hm
  calc
    _ = U.ι ≫ isospectralPairToHilbert S hn hm ≫ inputCyclePair S hn hm ≫ cycleMultiply S n m := by
      rw [isospectralPairUnionHilbertMap, Category.assoc, globalUnionToFerrers_comp_ferrersCycleMap,
        ← Category.assoc, isospectralPairDisjointToHilbertOpen_comp_ι, inputCycleProduct]
      simp only [U, Category.assoc]
    _ = U.ι ≫ isospectralPairToOrderedPoints S hn hm ≫ orderedInputCycles S n m ≫ cycleMultiply S n m := by
      simpa only [Category.assoc] using congrArg (fun u ↦ U.ι ≫ u ≫ cycleMultiply S n m)
        (isospectralPair_cycles_eq S hn hm)
    _ = _ := by
      simp only [U, isospectralPairUnionOrderedMap, Category.assoc, orderedAppendMap_comp_orderedCycleMap]

/-- Unite an isospectral pair over a reduced source in the disjoint open. -/
def isospectralPairUnion {T : Scheme.{u}} [IsReduced T]
    (a : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme)) (h : 0 < n + m) :
    T ⟶ isospectralHilbertScheme S h :=
  isospectralLift S h (a ≫ isospectralPairUnionHilbertMap S hn hm h)
    (a ≫ isospectralPairUnionOrderedMap S hn hm) (by
      simp only [Category.assoc, isospectralPairUnion_compatible])

@[reassoc (attr := simp)]
theorem isospectralPairUnion_toHilbert {T : Scheme.{u}} [IsReduced T]
    (a : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme)) (h : 0 < n + m) :
    isospectralPairUnion S hn hm a h ≫ isospectralToHilbert S h =
      a ≫ isospectralPairUnionHilbertMap S hn hm h :=
  isospectralLift_toHilbert S h _ _ _

@[reassoc (attr := simp)]
theorem isospectralPairUnion_toOrderedPoints {T : Scheme.{u}} [IsReduced T]
    (a : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme)) (h : 0 < n + m) :
    isospectralPairUnion S hn hm a h ≫ isospectralToOrderedPoints S h =
      a ≫ isospectralPairUnionOrderedMap S hn hm :=
  isospectralLift_toOrderedPoints S h _ _ _

/-- The forward morphism from the reduced disjoint open of the isospectral product. -/
abbrev reducedIsospectralPairUnion (h : 0 < n + m) :
    schemeReduction (isospectralPairDisjointOpen S hn hm : Scheme) ⟶ isospectralHilbertScheme S h :=
  isospectralPairUnion S hn hm (schemeReductionι _) h

end QtSelection.Geometry.MonomialChart.Atlas
