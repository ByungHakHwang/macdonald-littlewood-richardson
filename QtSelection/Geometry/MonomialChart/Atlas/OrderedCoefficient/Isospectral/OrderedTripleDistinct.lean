import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Distinct
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTriple

/-!
# The ordered union triple over distinct configurations
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "left" => isospectralPairAppend K hn hm
local notation "right" => isospectralToOrderedPoints K h
local notation "V" => orderedDistinctOpen K (n + m)
local notation "P" => (left ⁻¹ᵁ V)
local notation "O" => isospectralDistinctOpen K h

/-- The two input factors of the ordered union triple. -/
abbrev orderedUnionTripleToInput : orderedUnionTriple K hn hm h ⟶ isospectralPair K hn hm :=
  (orderedUnionTripleIso K hn hm h).hom ≫ pullback.fst left right

/-- The output factor of the ordered union triple. -/
abbrev orderedUnionTripleToOutput : orderedUnionTriple K hn hm h ⟶ isospectralHilbertScheme K h :=
  (orderedUnionTripleIso K hn hm h).hom ≫ pullback.snd left right

/-- The common ordered labels of a triple. -/
abbrev orderedUnionTripleToOrdered : orderedUnionTriple K hn hm h ⟶ orderedPointSpace K (n + m) :=
  orderedUnionTripleToInput K hn hm h ≫ left

local notation "i" => orderedUnionTripleToInput K hn hm h
local notation "o" => orderedUnionTripleToOutput K hn hm h
local notation "a" => orderedUnionTripleToOrdered K hn hm h

theorem orderedUnionTripleToOrdered_eq_output : a = o ≫ right := by
  simpa only [orderedUnionTripleToOrdered, orderedUnionTripleToInput, orderedUnionTripleToOutput,
    Category.assoc] using congrArg ((orderedUnionTripleIso K hn hm h).hom ≫ ·)
      (pullback.condition (f := left) (g := right))

private theorem orderedUnionTriple_isPullback : IsPullback i o left right :=
  IsPullback.of_iso_pullback ⟨orderedUnionTripleToOrdered_eq_output K hn hm h⟩
    (orderedUnionTripleIso K hn hm h) rfl rfl

/-- The open of triples whose common labels are pairwise distinct. -/
abbrev orderedUnionTripleDistinctOpen : (orderedUnionTriple K hn hm h).Opens := a ⁻¹ᵁ V

local notation "U" => orderedUnionTripleDistinctOpen K hn hm h

/-- The input projection on the distinct open. -/
abbrev orderedUnionTripleDistinctToInput : (U : Scheme) ⟶ (P : Scheme) :=
  Scheme.Hom.resLE i P U (by rw [← Scheme.Hom.comp_preimage])

/-- The output projection on the distinct open. -/
abbrev orderedUnionTripleDistinctToOutput : (U : Scheme) ⟶ (O : Scheme) :=
  Scheme.Hom.resLE o O U (by
    change a ⁻¹ᵁ V ≤ o ⁻¹ᵁ right ⁻¹ᵁ V
    rw [← Scheme.Hom.comp_preimage, ← orderedUnionTripleToOrdered_eq_output K hn hm h])

/-- The common ordered configuration of a distinct triple. -/
abbrev orderedUnionTripleDistinctToOrdered : (U : Scheme) ⟶ (V : Scheme) :=
  Scheme.Hom.resLE a V U le_rfl

local notation "iU" => orderedUnionTripleDistinctToInput K hn hm h
local notation "oU" => orderedUnionTripleDistinctToOutput K hn hm h
local notation "aU" => orderedUnionTripleDistinctToOrdered K hn hm h
local notation "leftU" => Scheme.Hom.resLE left V P le_rfl
local notation "rightU" => isospectralDistinctToOrdered K h

@[reassoc (attr := simp)]
theorem orderedUnionTripleDistinctToInput_comp_ι : iU ≫ (P).ι = (U).ι ≫ i :=
  Scheme.Hom.resLE_comp_ι _ _

@[reassoc (attr := simp)]
theorem orderedUnionTripleDistinctToOutput_comp_ι : oU ≫ (O).ι = (U).ι ≫ o :=
  Scheme.Hom.resLE_comp_ι _ _

@[reassoc (attr := simp)]
theorem orderedUnionTripleDistinctToOrdered_comp_ι : aU ≫ (V).ι = (U).ι ≫ a :=
  Scheme.Hom.resLE_comp_ι _ _

private theorem orderedUnionTripleDistinct_isPullback : IsPullback iU oU leftU rightU := by
  refine Scheme.Hom.isPullback_resLE (orderedUnionTriple_isPullback K hn hm h) le_rfl le_rfl ?_
  change a ⁻¹ᵁ V = i ⁻¹ᵁ left ⁻¹ᵁ V ⊓ o ⁻¹ᵁ right ⁻¹ᵁ V
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    ← orderedUnionTripleToOrdered_eq_output K hn hm h]
  exact (inf_idem _).symm

variable [IsAlgClosed K]

private abbrev distinctH4 : (P : Scheme) ≅ (O : Scheme) :=
  isospectralDisjointBlockIsoOver K hn hm h V
    (orderedDistinctOpen_le_orderedBlocksSeparatedOpen K n m)

private theorem distinctH4_comp_ordered : (distinctH4 K hn hm h).hom ≫ rightU = leftU := by
  apply (cancel_mono (V).ι).mp
  simp only [Category.assoc, Scheme.Hom.resLE_comp_ι]
  exact isospectralDisjointBlockIsoOver_hom_toOrderedPoints K hn hm h V
    (orderedDistinctOpen_le_orderedBlocksSeparatedOpen K n m)

/-- Forgetting the Hilbert ideals identifies the ordered triple on the distinct locus with
the ordered configuration space. -/
def orderedUnionTripleDistinctIso : (U : Scheme) ≅ (V : Scheme) := by
  let : IsIso rightU := isospectralDistinctToOrdered_isIso K h
  let : IsIso iU := (orderedUnionTripleDistinct_isPullback K hn hm h).isIso_fst_of_isIso
  exact asIso iU ≪≫ distinctH4 K hn hm h ≪≫ isospectralDistinctIso K h

@[simp]
theorem orderedUnionTripleDistinctIso_hom : (orderedUnionTripleDistinctIso K hn hm h).hom = aU := by
  change iU ≫ (distinctH4 K hn hm h).hom ≫ rightU = aU
  rw [distinctH4_comp_ordered K hn hm h]
  apply (cancel_mono (V).ι).mp
  simp only [Category.assoc, Scheme.Hom.resLE_comp_ι,
    orderedUnionTripleDistinctToInput_comp_ι_assoc,
    orderedUnionTripleToOrdered]

private theorem orderedUnionTripleDistinctToOutput_eq_union : oU = iU ≫ (distinctH4 K hn hm h).hom := by
  let : IsIso rightU := isospectralDistinctToOrdered_isIso K h
  apply (cancel_mono rightU).mp
  rw [Category.assoc, distinctH4_comp_ordered K hn hm h]
  exact (orderedUnionTripleDistinct_isPullback K hn hm h).w.symm

/-- The input Hilbert families of a distinct ordered triple are disjoint. -/
def orderedUnionTripleDistinctToDisjointInputs : (U : Scheme) ⟶ (disjointPairOpen K hn hm : Scheme) :=
  iU ≫ (isospectralPair K hn hm).homOfLE
      (preimage_le_isospectralPairDisjointOpen K hn hm V
        (orderedDistinctOpen_le_orderedBlocksSeparatedOpen K n m)) ≫
    isospectralPairDisjointToHilbertOpen K hn hm

omit [IsAlgClosed K] in
@[reassoc (attr := simp)]
theorem orderedUnionTripleToAmbient_fst : orderedUnionTripleToAmbient K hn hm h ≫
    pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h) = i ≫ isospectralPairToHilbert K hn hm := by
  simp [orderedUnionTripleToAmbient, isospectralTripleToAmbient, orderedUnionTripleToInput,
    orderedUnionTripleIso, Category.assoc]

omit [IsAlgClosed K] in
@[reassoc (attr := simp)]
theorem orderedUnionTripleToAmbient_snd : orderedUnionTripleToAmbient K hn hm h ≫
    pullback.snd (inputPairToBase K hn hm) (ferrersToBase K h) = o ≫ isospectralToHilbert K h := by
  simp [orderedUnionTripleToAmbient, isospectralTripleToAmbient, orderedUnionTripleToOutput,
    orderedUnionTripleIso, Category.assoc]

set_option maxHeartbeats 600000 in
/-- On the distinct open, the ordered triple maps to the actual graph of disjoint union. -/
theorem orderedUnionTripleDistinct_comp_toAmbient :
    (U).ι ≫ orderedUnionTripleToAmbient K hn hm h =
      orderedUnionTripleDistinctToDisjointInputs K hn hm h ≫ globalUnionGraphMap K hn hm h := by
  apply pullback.hom_ext
  · calc
      _ = (U).ι ≫ i ≫ isospectralPairToHilbert K hn hm := by
        rw [Category.assoc (U).ι, orderedUnionTripleToAmbient_fst]
      _ = iU ≫ (P).ι ≫ isospectralPairToHilbert K hn hm :=
        (Category.assoc (U).ι (i) (isospectralPairToHilbert K hn hm)).symm.trans
          ((congrArg (· ≫ isospectralPairToHilbert K hn hm)
            (orderedUnionTripleDistinctToInput_comp_ι K hn hm h)).symm.trans
              (Category.assoc (iU) (P).ι (isospectralPairToHilbert K hn hm)))
      _ = _ := by
        simp only [Category.assoc, globalUnionGraphMap_fst, orderedUnionTripleDistinctToDisjointInputs,
          isospectralPairDisjointToHilbertOpen_comp_ι, Scheme.homOfLE_ι_assoc]
  · have heHil : (distinctH4 K hn hm h).hom ≫ (O).ι ≫ isospectralToHilbert K h =
        (isospectralPair K hn hm).homOfLE (preimage_le_isospectralPairDisjointOpen K hn hm V
          (orderedDistinctOpen_le_orderedBlocksSeparatedOpen K n m)) ≫
        isospectralPairUnionHilbertMap K hn hm h :=
      isospectralDisjointBlockIsoOver_hom_toHilbert K hn hm h V
        (orderedDistinctOpen_le_orderedBlocksSeparatedOpen K n m)
    calc
      _ = (U).ι ≫ o ≫ isospectralToHilbert K h := by
        rw [Category.assoc (U).ι, orderedUnionTripleToAmbient_snd]
      _ = oU ≫ (O).ι ≫ isospectralToHilbert K h :=
        (Category.assoc (U).ι (o) (isospectralToHilbert K h)).symm.trans
          ((congrArg (· ≫ isospectralToHilbert K h)
            (orderedUnionTripleDistinctToOutput_comp_ι K hn hm h)).symm.trans
              (Category.assoc (oU) (O).ι (isospectralToHilbert K h)))
      _ = iU ≫ (distinctH4 K hn hm h).hom ≫ (O).ι ≫ isospectralToHilbert K h := by
        rw [orderedUnionTripleDistinctToOutput_eq_union K hn hm h, Category.assoc]
      _ = _ := by
        rw [heHil, Category.assoc (orderedUnionTripleDistinctToDisjointInputs K hn hm h),
          globalUnionGraphMap_snd]
        simp only [orderedUnionTripleDistinctToDisjointInputs, isospectralPairUnionHilbertMap, Category.assoc]

/-- The distinct locus maps canonically to the schematic closure of the union graph. -/
def orderedUnionTripleDistinctToGraphClosure : (U : Scheme) ⟶ globalUnionGraphClosure K hn hm h :=
  orderedUnionTripleDistinctToDisjointInputs K hn hm h ≫ (globalUnionGraphMap K hn hm h).toImage

@[reassoc (attr := simp)]
theorem orderedUnionTripleDistinctToGraphClosure_comp :
    orderedUnionTripleDistinctToGraphClosure K hn hm h ≫ (globalUnionGraphMap K hn hm h).imageι =
      (U).ι ≫ orderedUnionTripleToAmbient K hn hm h := by
  rw [orderedUnionTripleDistinctToGraphClosure, Category.assoc, Scheme.Hom.toImage_imageι,
    orderedUnionTripleDistinct_comp_toAmbient]

end QtSelection.Geometry.MonomialChart.Atlas
