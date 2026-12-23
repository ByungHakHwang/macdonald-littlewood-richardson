import QtSelection.Geometry.ReducedSchemeProduct
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SeparatedForward

/-!
# The isospectral product over an algebraically closed field

The fibre product of two isospectral Hilbert schemes over an algebraically
closed field is already reduced. The disjoint-union map is therefore defined
on the disjoint open of the product itself.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra ℚ K] {n m : ℕ}

instance isospectralPair_isReduced (hn : 0 < n) (hm : 0 < m) :
    IsReduced (isospectralPair K hn hm) :=
  isReduced_pullback_of_locallyOfFiniteType (isospectralToBase K hn) (isospectralToBase K hm)

variable (hn : 0 < n) (hm : 0 < m)

/-- Forward disjoint union on the open of the product of two isospectral schemes. -/
abbrev isospectralPairDisjointUnion (h : 0 < n + m) :
    (isospectralPairDisjointOpen K hn hm : Scheme) ⟶ isospectralHilbertScheme K h :=
  isospectralPairUnion K hn hm (𝟙 _) h

@[reassoc (attr := simp)]
theorem isospectralPairDisjointUnion_toHilbert (h : 0 < n + m) :
    isospectralPairDisjointUnion K hn hm h ≫ isospectralToHilbert K h =
      isospectralPairUnionHilbertMap K hn hm h := by simp

@[reassoc (attr := simp)]
theorem isospectralPairDisjointUnion_toOrderedPoints (h : 0 < n + m) :
    isospectralPairDisjointUnion K hn hm h ≫ isospectralToOrderedPoints K h =
      isospectralPairUnionOrderedMap K hn hm := by simp

@[reassoc (attr := simp)]
theorem schemeReductionι_comp_isospectralPairDisjointUnion (h : 0 < n + m) :
    schemeReductionι _ ≫ isospectralPairDisjointUnion K hn hm h =
      reducedIsospectralPairUnion K hn hm h := by
  apply isospectral_hom_ext K h <;>
    simp only [Category.assoc, Category.id_comp, isospectralPairUnion_toHilbert,
      isospectralPairUnion_toOrderedPoints]

/-- The disjoint-union morphism with its output restricted to the separated-block open. -/
abbrev isospectralPairDisjointUnionToSeparatedOpen (h : 0 < n + m) :
    (isospectralPairDisjointOpen K hn hm : Scheme) ⟶
      (isospectralBlocksSeparatedOpen K h : Scheme) :=
  isospectralPairUnionToSeparatedOpen K hn hm (𝟙 _) h

@[reassoc (attr := simp)]
theorem isospectralPairDisjointUnionToSeparatedOpen_comp_ι (h : 0 < n + m) :
    isospectralPairDisjointUnionToSeparatedOpen K hn hm h ≫ (isospectralBlocksSeparatedOpen K h).ι =
      isospectralPairDisjointUnion K hn hm h :=
  isospectralPairUnionToSeparatedOpen_comp_ι K hn hm _ h

@[reassoc (attr := simp)]
theorem schemeReductionι_comp_isospectralPairDisjointUnionToSeparatedOpen (h : 0 < n + m) :
    schemeReductionι _ ≫ isospectralPairDisjointUnionToSeparatedOpen K hn hm h =
      reducedIsospectralPairUnionToSeparatedOpen K hn hm h := by
  apply (cancel_mono (isospectralBlocksSeparatedOpen K h).ι).mp
  simp only [Category.assoc, isospectralPairUnionToSeparatedOpen_comp_ι]
  exact schemeReductionι_comp_isospectralPairDisjointUnion K hn hm h

end QtSelection.Geometry.MonomialChart.Atlas
