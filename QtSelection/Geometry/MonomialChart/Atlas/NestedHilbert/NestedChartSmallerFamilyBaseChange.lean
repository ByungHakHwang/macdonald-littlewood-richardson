import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedChartSmallerFamilyClassification

/-!
# The original smaller Ferrers family on an affine nested refinement
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

/-- Extending the original smaller Ferrers family through the composite
coefficient map classifies the smaller member of the actual nested point. -/
theorem nestedChartRefinement_smallFamily_of_universalBaseChange
    (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
    (hn : 0 < n) {T : Type u} [CommRing T] [Algebra K T] (f : nestedChartRing K D E →ₐ[K] T) :
    (universalAffineFamily K (ferrersWords D) (by simp : _ = n)).baseChange
      (f.comp (nestedChartSmallerCoeffHom K D E)).toRingHom =
    nestedHilbertFirstFamily K n (n + 1)
      ((Spec.map (CommRingCat.ofHom f.toRingHom) ≫ nestedChartToGlobal K D E hn (Nat.succ_pos n)) ≫
        nestedHilbertInclusion K n (n + 1)) := by
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
  exact (chartAffineFamily_eq_baseChange (f.comp (nestedChartSmallerCoeffHom K D E)) (by simp) hi).symm.trans
    (nestedChartRefinement_smallFamily_eq_chartAffineFamily K D E hn f).symm

end QtSelection.Geometry.MonomialChart.Atlas
