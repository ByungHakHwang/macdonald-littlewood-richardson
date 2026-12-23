import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.LocalInverse
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.ReducedProduct
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.RestrictBlocks
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SlopeChartData
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.UnionInjective

/-!
# Disjoint-block factorization of the isospectral Hilbert scheme

The separated-block open is the reduction of the disjoint product over any
rational base. Over an algebraically closed field the product is reduced and
the factorization uses the disjoint product itself.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

section GeneralBase

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

private abbrev slopeCover := (isospectralSlopeCover S h).openCover

private theorem exists_slopeChartInverse (i : (slopeCover S h).I₀) :
    ∃ b : (slopeCover S h).X i ⟶ (isospectralPairDisjointOpen S hn hm : Scheme),
      isospectralPairUnionToSeparatedOpen S hn hm b h = (slopeCover S h).f i := by
  let j : IsospectralSlopeChart S h := i
  have hReduced : _root_.IsReduced (IsospectralSlopeChartRing S h j) :=
    AlgebraicGeometry.IsReduced.component_reduced j.openSet
  obtain ⟨b, hb⟩ := @exists_chartInverse_isospectralPairUnion S _ _
    (IsospectralSlopeChartRing S h j) _ hReduced _ n m hn hm h
    (isospectralSlopeChartToIsospectral S h j) j.diagram
    (isospectralSlopeChartFerrersPoint S h j) (isospectralSlopeChartFirstBlock S h j)
    (isospectralSlopeChartSecondBlock S h j)
    (algebraMap S (IsospectralSlopeChartRing S h j) (algebraMap ℚ S j.slope))
    (isospectralSlopeChartToIsospectral_comp_toHilbert S h j)
    (isospectralSlopeChartToIsospectral_comp_toOrderedPoints S h j)
    (isUnit_isospectralSlopeChart_pencilValue_sub S h j)
  refine ⟨b, (cancel_mono (isospectralBlocksSeparatedOpen S h).ι).mp ?_⟩
  exact (isospectralPairUnionToSeparatedOpen_comp_ι S hn hm (T := (slopeCover S h).X i) b h).trans hb

private def slopeChartInverse (i : (slopeCover S h).I₀) :
    (slopeCover S h).X i ⟶ (isospectralPairDisjointOpen S hn hm : Scheme) :=
  (exists_slopeChartInverse S hn hm h i).choose

private theorem union_slopeChartInverse (i : (slopeCover S h).I₀) :
    isospectralPairUnionToSeparatedOpen S hn hm (slopeChartInverse S hn hm h i) h =
      (slopeCover S h).f i :=
  (exists_slopeChartInverse S hn hm h i).choose_spec

private theorem slopeChartInverse_compatible (i j : (slopeCover S h).I₀) :
    pullback.fst ((slopeCover S h).f i) ((slopeCover S h).f j) ≫ slopeChartInverse S hn hm h i =
      pullback.snd _ _ ≫ slopeChartInverse S hn hm h j := by
  let : IsReduced (pullback ((slopeCover S h).f i) ((slopeCover S h).f j)) :=
    isReduced_of_isOpenImmersion (pullback.fst ((slopeCover S h).f i) ((slopeCover S h).f j))
  apply eq_of_isospectralPairUnionToSeparatedOpen_eq S hn hm _ _ h
  rw [← comp_isospectralPairUnionToSeparatedOpen, ← comp_isospectralPairUnionToSeparatedOpen,
    union_slopeChartInverse, union_slopeChartInverse]
  exact pullback.condition

/-- The ordered block decomposition of a separated isospectral family. -/
def isospectralSeparatedBlockSplit : (isospectralBlocksSeparatedOpen S h : Scheme) ⟶
    (isospectralPairDisjointOpen S hn hm : Scheme) :=
  (slopeCover S h).glueMorphisms (slopeChartInverse S hn hm h)
    (slopeChartInverse_compatible S hn hm h)

@[reassoc (attr := simp)]
private theorem slopeCover_comp_isospectralSeparatedBlockSplit (i : (slopeCover S h).I₀) :
    (slopeCover S h).f i ≫ isospectralSeparatedBlockSplit S hn hm h =
      slopeChartInverse S hn hm h i :=
  (slopeCover S h).ι_glueMorphisms _ _ i

@[simp]
theorem isospectralPairUnionToSeparatedOpen_split :
    isospectralPairUnionToSeparatedOpen S hn hm (isospectralSeparatedBlockSplit S hn hm h) h =
      𝟙 _ := by
  apply (slopeCover S h).hom_ext
  intro i
  rw [comp_isospectralPairUnionToSeparatedOpen, slopeCover_comp_isospectralSeparatedBlockSplit,
    union_slopeChartInverse, Category.comp_id]

/-- The factorization of the isospectral scheme over ordered points with disjoint blocks, over a
rational base. The disjoint product is taken with its reduced structure. -/
def reducedIsospectralDisjointBlockIso :
    schemeReduction (isospectralPairDisjointOpen S hn hm : Scheme) ≅
      (isospectralBlocksSeparatedOpen S h : Scheme) where
  hom := reducedIsospectralPairUnionToSeparatedOpen S hn hm h
  inv := liftToSchemeReduction (isospectralSeparatedBlockSplit S hn hm h)
  hom_inv_id := by
    apply (cancel_mono (schemeReductionι (isospectralPairDisjointOpen S hn hm : Scheme))).mp
    simp only [Category.assoc, liftToSchemeReduction_comp, Category.id_comp]
    apply eq_of_isospectralPairUnionToSeparatedOpen_eq S hn hm _ _ h
    rw [← comp_isospectralPairUnionToSeparatedOpen, isospectralPairUnionToSeparatedOpen_split,
      Category.comp_id]
  inv_hom_id := by
    rw [reducedIsospectralPairUnionToSeparatedOpen, comp_isospectralPairUnionToSeparatedOpen,
      liftToSchemeReduction_comp, isospectralPairUnionToSeparatedOpen_split]

end GeneralBase

variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra ℚ K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The factorization of the actual isospectral scheme over ordered points with disjoint blocks,
over an algebraically closed field. -/
def isospectralDisjointBlockIso : (isospectralPairDisjointOpen K hn hm : Scheme) ≅
    (isospectralBlocksSeparatedOpen K h : Scheme) where
  hom := isospectralPairDisjointUnionToSeparatedOpen K hn hm h
  inv := isospectralSeparatedBlockSplit K hn hm h
  hom_inv_id := by
    apply eq_of_isospectralPairUnionToSeparatedOpen_eq K hn hm _ _ h
    rw [← comp_isospectralPairUnionToSeparatedOpen, isospectralPairUnionToSeparatedOpen_split,
      Category.comp_id]
  inv_hom_id := by
    rw [isospectralPairDisjointUnionToSeparatedOpen, comp_isospectralPairUnionToSeparatedOpen,
      Category.comp_id, isospectralPairUnionToSeparatedOpen_split]

@[reassoc (attr := simp)]
theorem isospectralDisjointBlockIso_hom_toOrderedPoints :
    (isospectralDisjointBlockIso K hn hm h).hom ≫ (isospectralBlocksSeparatedOpen K h).ι ≫
      isospectralToOrderedPoints K h =
      (isospectralPairDisjointOpen K hn hm).ι ≫ isospectralPairAppendedPoints K hn hm := by
  change isospectralPairDisjointUnionToSeparatedOpen K hn hm h ≫
    (isospectralBlocksSeparatedOpen K h).ι ≫ isospectralToOrderedPoints K h = _
  rw [isospectralPairDisjointUnionToSeparatedOpen_comp_ι_assoc,
    isospectralPairDisjointUnion_toOrderedPoints]
  rfl

@[reassoc (attr := simp)]
theorem isospectralDisjointBlockIso_hom_toHilbert :
    (isospectralDisjointBlockIso K hn hm h).hom ≫ (isospectralBlocksSeparatedOpen K h).ι ≫
      isospectralToHilbert K h = isospectralPairUnionHilbertMap K hn hm h := by
  change isospectralPairDisjointUnionToSeparatedOpen K hn hm h ≫
    (isospectralBlocksSeparatedOpen K h).ι ≫ isospectralToHilbert K h = _
  rw [isospectralPairDisjointUnionToSeparatedOpen_comp_ι_assoc,
    isospectralPairDisjointUnion_toHilbert]

variable (V : (orderedPointSpace K (n + m)).Opens) (hV : V ≤ orderedBlocksSeparatedOpen K n m)

/-- The block factorization over an arbitrary cross-block separated open in the ordered
configuration space. -/
def isospectralDisjointBlockIsoOver :
    (isospectralPairAppendedPoints K hn hm ⁻¹ᵁ V : Scheme) ≅
      (isospectralToOrderedPoints K h ⁻¹ᵁ V : Scheme) :=
  isospectralRestrictBlocks K hn hm h (isospectralDisjointBlockIso K hn hm h)
    (isospectralDisjointBlockIso_hom_toOrderedPoints K hn hm h) V hV

@[reassoc (attr := simp)]
theorem isospectralDisjointBlockIsoOver_hom_toOrderedPoints :
    (isospectralDisjointBlockIsoOver K hn hm h V hV).hom ≫
      (isospectralToOrderedPoints K h ⁻¹ᵁ V).ι ≫ isospectralToOrderedPoints K h =
    (isospectralPairAppendedPoints K hn hm ⁻¹ᵁ V).ι ≫ isospectralPairAppendedPoints K hn hm :=
  isospectralRestrictBlocks_hom_toOrderedPoints K hn hm h _ _ V hV

@[reassoc]
theorem isospectralDisjointBlockIsoOver_hom_toHilbert :
    (isospectralDisjointBlockIsoOver K hn hm h V hV).hom ≫
      (isospectralToOrderedPoints K h ⁻¹ᵁ V).ι ≫ isospectralToHilbert K h =
    (isospectralPair K hn hm).homOfLE (preimage_le_isospectralPairDisjointOpen K hn hm V hV) ≫
      isospectralPairUnionHilbertMap K hn hm h :=
  isospectralRestrictBlocks_hom_toHilbert K hn hm h _ _ V hV
    (isospectralDisjointBlockIso_hom_toHilbert K hn hm h)

end QtSelection.Geometry.MonomialChart.Atlas
