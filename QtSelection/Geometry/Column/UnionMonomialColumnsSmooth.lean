import QtSelection.Geometry.Column.UnionChartSmooth
import QtSelection.Geometry.Column.UnionMonomialColumns
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothChart

/-!
# Smoothness at the actual punctual triple of columns
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas Replication

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The three standard monomial column families determine a smooth point
of the actual union graph closure. -/
theorem exists_smooth_monomialColumns_globalUnionGraphClosure :
    ∃ p : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm h,
      p ≫ (globalUnionGraphMap K hn hm h).imageι =
        familyTriplePoint (S := K) hn hm h
          (curvilinearColumnDiagram_card n ▸ namedDiagramAffineFamily K (curvilinearColumnDiagram n))
          (curvilinearColumnDiagram_card m ▸ namedDiagramAffineFamily K (curvilinearColumnDiagram m))
          (curvilinearColumnDiagram_card (n + m) ▸
            namedDiagramAffineFamily K (curvilinearColumnDiagram (n + m))) ∧
      p (⊥ : PrimeSpectrum K) ∈ (globalUnionGraphClosureToBase K hn hm h).smoothLocus := by
  obtain ⟨p, hp⟩ := exists_monomialColumns_curvilinearGraphRestriction K hn hm h
  let i := pullback.snd (curvilinearTripleToAmbient K hn hm h) (globalUnionGraphMap K hn hm h).imageι
  let π := globalUnionGraphClosureToBase K hn hm h
  let hSmooth : Smooth (i ≫ π) := curvilinearGraphRestriction_smooth K hn hm h
  have hMem : p (⊥ : PrimeSpectrum K) ∈ (i ≫ π).smoothLocus := by
    rw [(i ≫ π).smoothLocus_eq_top]
    trivial
  rw [← Scheme.Hom.preimage_smoothLocus_eq i π] at hMem
  exact ⟨p ≫ i, (Category.assoc _ _ _).trans hp, hMem⟩

end QtSelection.Geometry.Column
