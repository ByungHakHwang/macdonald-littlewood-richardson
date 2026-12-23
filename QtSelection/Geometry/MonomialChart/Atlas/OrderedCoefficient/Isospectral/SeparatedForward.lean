import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.DisjointOpen

/-!
# The forward union with separated ordered output
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ}

/-- The open of the isospectral output where the chosen two blocks of labels are separated. -/
abbrev isospectralBlocksSeparatedOpen (h : 0 < n + m) : (isospectralHilbertScheme S h).Opens :=
  isospectralToOrderedPoints S h ⁻¹ᵁ orderedBlocksSeparatedOpen S n m

/-- The isospectral union on a reduced source has separated output labels. -/
def isospectralPairUnionToSeparatedOpen (hn : 0 < n) (hm : 0 < m) {T : Scheme.{u}} [IsReduced T]
    (a : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme)) (h : 0 < n + m) :
    T ⟶ (isospectralBlocksSeparatedOpen S h : Scheme) :=
  IsOpenImmersion.lift (isospectralBlocksSeparatedOpen S h).ι (isospectralPairUnion S hn hm a h) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (isospectralPairUnion S hn hm a h ≫ isospectralToOrderedPoints S h) x ∈
      orderedBlocksSeparatedOpen S n m
    rw [isospectralPairUnion_toOrderedPoints]
    let U := isospectralPairDisjointOpen S hn hm
    have hx : U.ι (a x) ∈ U := by
      change U.ι (a x) ∈ (U : Set (isospectralPair S hn hm))
      rw [← Scheme.Opens.range_ι]
      exact ⟨a x, rfl⟩
    exact (le_of_eq (isospectralPairDisjointOpen_eq_orderedPreimage S hn hm)) hx)

@[reassoc (attr := simp)]
theorem isospectralPairUnionToSeparatedOpen_comp_ι (hn : 0 < n) (hm : 0 < m)
    {T : Scheme.{u}} [IsReduced T] (a : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme))
    (h : 0 < n + m) :
    isospectralPairUnionToSeparatedOpen S hn hm a h ≫ (isospectralBlocksSeparatedOpen S h).ι =
      isospectralPairUnion S hn hm a h :=
  IsOpenImmersion.lift_fac _ _ _

/-- The forward morphism over the reduction of the open of disjoint input pairs. -/
abbrev reducedIsospectralPairUnionToSeparatedOpen (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m) :
    schemeReduction (isospectralPairDisjointOpen S hn hm : Scheme) ⟶
      (isospectralBlocksSeparatedOpen S h : Scheme) :=
  isospectralPairUnionToSeparatedOpen S hn hm (schemeReductionι _) h

end QtSelection.Geometry.MonomialChart.Atlas
