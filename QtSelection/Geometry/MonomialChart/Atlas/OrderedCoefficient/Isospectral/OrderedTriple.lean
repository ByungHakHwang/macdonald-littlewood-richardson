import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SchemeForward

/-!
# The ordered triple scheme of the union graph

The ordered triple scheme is the actual fibre product over the ordered
coordinates. Its relative-product presentation exhibits it as a closed
subscheme of the three isospectral schemes and finite over the corresponding
three Hilbert schemes.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m)

local notation "pairBase" => pullback.fst (isospectralToBase S hn) (isospectralToBase S hm) ≫
  isospectralToBase S hn

omit [Algebra ℚ S] in
private theorem orderedAppendMap_over_base :
    orderedAppendMap S n m ≫ orderedPointToBase S (n + m) =
      pullback.fst (orderedPointToBase S n) (orderedPointToBase S m) ≫ orderedPointToBase S n := by
  rw [← orderedCycleMap_comp_toBase, orderedAppendMap_comp_orderedCycleMap_assoc,
    cycleMultiply_comp_toBase, orderedInputCycles_fst_assoc,
    orderedCycleMap_comp_toBase]

/-- The ordered coordinates of the two input blocks form one ordered list. -/
abbrev isospectralPairAppend : isospectralPair S hn hm ⟶ orderedPointSpace S (n + m) :=
  isospectralPairToOrderedPoints S hn hm ≫ orderedAppendMap S n m

@[reassoc (attr := simp)]
theorem isospectralPairAppend_over_base :
    isospectralPairAppend S hn hm ≫ orderedPointToBase S (n + m) = pairBase := by
  rw [Category.assoc, orderedAppendMap_over_base, isospectralPairToOrderedPoints_fst_assoc]
  exact congrArg (pullback.fst (isospectralToBase S hn) (isospectralToBase S hm) ≫ ·)
    (isospectralToOrderedPoints_comp_toBase S hn)

instance isospectralPairToHilbert_isFinite : IsFinite (isospectralPairToHilbert S hn hm) := by
  exact MorphismProperty.pullbackMap (P := @IsFinite) (f := isospectralToBase S hn)
    (g := isospectralToBase S hm) (inferInstance : IsFinite (isospectralToHilbert S hn))
    (inferInstance : IsFinite (isospectralToHilbert S hm)) rfl rfl

variable (h : 0 < n + m)

/-- The product of the three isospectral schemes over the coefficient base. -/
abbrev isospectralTriple : Scheme.{u} := pullback pairBase (isospectralToBase S h)

private theorem pairBase_eq : pairBase = isospectralPairToHilbert S hn hm ≫ inputPairToBase S hn hm := by
  rw [isospectralPairToHilbert_fst_assoc]
  rfl

/-- Forget all labels in the triple. -/
def isospectralTripleToAmbient : isospectralTriple S hn hm h ⟶ unionGraphAmbient S hn hm h :=
  pullback.map pairBase (isospectralToBase S h)
    (inputPairToBase S hn hm) (ferrersToBase S h)
    (isospectralPairToHilbert S hn hm) (isospectralToHilbert S h) (𝟙 _)
    ((Category.comp_id _).trans (pairBase_eq S hn hm)) (Category.comp_id _)

instance : IsFinite (isospectralTripleToAmbient S hn hm h) :=
  MorphismProperty.pullbackMap (P := @IsFinite) (f := pairBase) (g := isospectralToBase S h)
    (inferInstance : IsFinite (isospectralPairToHilbert S hn hm))
    (inferInstance : IsFinite (isospectralToHilbert S h)) (pairBase_eq S hn hm) rfl

local notation "inputProjection" => pullback.fst pairBase (isospectralToBase S h)
local notation "outputProjection" => pullback.snd pairBase (isospectralToBase S h)
local notation "inputLabels" => inputProjection ≫ isospectralPairAppend S hn hm
local notation "outputLabels" => outputProjection ≫ isospectralToOrderedPoints S h

/-- The ordered triple is cut out by equality of the input and output ordered lists. -/
abbrev orderedUnionTriple : Scheme.{u} := equalizer inputLabels outputLabels

/-- The closed embedding of the ordered triple into the product of the ordered schemes. -/
abbrev orderedUnionTripleInclusion : orderedUnionTriple S hn hm h ⟶ isospectralTriple S hn hm h :=
  equalizer.ι inputLabels outputLabels

instance : IsClosedImmersion (orderedUnionTripleInclusion S hn hm h) := inferInstance

/-- The ordered triple is finite over the three Hilbert factors. -/
abbrev orderedUnionTripleToAmbient : orderedUnionTriple S hn hm h ⟶ unionGraphAmbient S hn hm h :=
  orderedUnionTripleInclusion S hn hm h ≫ isospectralTripleToAmbient S hn hm h

instance : IsFinite (orderedUnionTripleToAmbient S hn hm h) := inferInstance

local notation "left" => isospectralPairAppend S hn hm
local notation "right" => isospectralToOrderedPoints S h
local notation "raw" => pullback left right

private theorem orderedUnionPullback_over_base :
    pullback.fst left right ≫ pairBase = pullback.snd left right ≫ isospectralToBase S h := by
  let toBase := orderedPointToBase S (n + m)
  calc
    _ = pullback.fst left right ≫ (left ≫ toBase) := by rw [isospectralPairAppend_over_base]
    _ = pullback.snd left right ≫ (right ≫ toBase) := by
      simpa only [Category.assoc] using congrArg (· ≫ toBase) (pullback.condition (f := left) (g := right))
    _ = _ := congrArg (pullback.snd left right ≫ ·) (isospectralToOrderedPoints_comp_toBase S h)

private def orderedUnionPullbackToTriple : raw ⟶ isospectralTriple S hn hm h :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _) (orderedUnionPullback_over_base S hn hm h)

@[reassoc (attr := simp)]
private theorem orderedUnionPullbackToTriple_fst :
    orderedUnionPullbackToTriple S hn hm h ≫ inputProjection = pullback.fst left right :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem orderedUnionPullbackToTriple_snd :
    orderedUnionPullbackToTriple S hn hm h ≫ outputProjection = pullback.snd left right :=
  pullback.lift_snd _ _ _

/-- The closed-subscheme presentation is the fibre product over the ordered point space. -/
def orderedUnionTripleIso : orderedUnionTriple S hn hm h ≅ raw where
  hom := pullback.lift (orderedUnionTripleInclusion S hn hm h ≫ inputProjection)
    (orderedUnionTripleInclusion S hn hm h ≫ outputProjection) (by
      simpa only [Category.assoc] using equalizer.condition inputLabels outputLabels)
  inv := equalizer.lift (orderedUnionPullbackToTriple S hn hm h) (by
    rw [orderedUnionPullbackToTriple_fst_assoc, orderedUnionPullbackToTriple_snd_assoc,
      pullback.condition])
  hom_inv_id := by
    apply equalizer.hom_ext
    simp only [Category.assoc, equalizer.lift_ι, Category.id_comp]
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

end QtSelection.Geometry.MonomialChart.Atlas
