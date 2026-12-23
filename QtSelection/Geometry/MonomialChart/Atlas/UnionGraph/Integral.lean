import QtSelection.Geometry.MonomialChart.Atlas.GeometricallyIrreducible
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTripleDistinct
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.ReducedAmbient

/-!
# Integrality of the union graph
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

instance inputPair_irreducibleSpace : IrreducibleSpace (inputPair K hn hm) := by
  change IrreducibleSpace (pullback (ferrersToBase K hn) (ferrersToBase K hm) : Scheme)
  infer_instance

/-- The disjoint input locus is nonempty, by the space of distinct ordered configurations. -/
theorem disjointPairOpen_nonempty : Nonempty (disjointPairOpen K hn hm : Scheme) := by
  let h := Nat.add_pos_left hn m
  obtain ⟨x, hx⟩ := orderedDistinctOpen_nonempty (n := n + m) K
  let p := (orderedUnionTripleDistinctIso K hn hm h).inv ⟨x, hx⟩
  exact ⟨orderedUnionTripleDistinctToDisjointInputs K hn hm h p⟩

instance disjointPairOpen_irreducibleSpace :
    IrreducibleSpace (disjointPairOpen K hn hm : Scheme) := by
  let : Nonempty (disjointPairOpen K hn hm : Scheme) := disjointPairOpen_nonempty K hn hm
  exact (disjointPairOpen K hn hm).ι.isOpenEmbedding.irreducibleSpace

/-- The schematic closure of the disjoint union graph is irreducible. -/
theorem globalUnionGraphClosure_irreducibleSpace :
    IrreducibleSpace (globalUnionGraphClosure K hn hm h) := by
  let hSource := disjointPairOpen_irreducibleSpace K hn hm
  let f := (globalUnionGraphMap K hn hm h).toImage
  have hDense : DenseRange f := IsDominant.denseRange (f := f)
  have hRange : IsIrreducible (Set.range fun p : (disjointPairOpen K hn hm : Scheme) ↦ f p) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (disjointPairOpen K hn hm : Scheme)).image
      f f.continuous.continuousOn
  refine (irreducibleSpace_def _).mpr ?_
  change IsIrreducible (Set.univ : Set (globalUnionGraphClosure K hn hm h))
  rw [← hDense.closure_range]
  exact hRange.closure

/-- The actual schematic union graph is integral. -/
theorem globalUnionGraphClosure_isIntegral : IsIntegral (globalUnionGraphClosure K hn hm h) :=
  (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨globalUnionGraphClosure_irreducibleSpace K hn hm h, isReduced_globalUnionGraphClosure K hn hm h⟩

end QtSelection.Geometry.MonomialChart.Atlas
