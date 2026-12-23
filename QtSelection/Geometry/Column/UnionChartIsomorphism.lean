import QtSelection.Geometry.Column.UnionChartRecognition
import QtSelection.Geometry.Column.UnionParameterGraph
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.ReducedAmbient

/-!
# The union graph on three curvilinear column charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "Params" => CurvilinearUnionRing K n m
local notation "U" => curvilinearTripleToAmbient K hn hm h
local notation "j" => curvilinearUnionParameterImmersion K hn hm h
local notation "G" => globalUnionGraphMap K hn hm h

private theorem preimage_disjointGraph_subset_parameterRange :
    U ⁻¹' Set.range G ⊆ Set.range j := by
  rintro x ⟨z, hz⟩
  let Y : Scheme := (disjointPairOpen K hn hm : Scheme)
  let L := ↥(Y.residueField z)
  let q := Y.fromSpecResidueField z
  have hRange : Set.range (q ≫ G) ⊆ Set.range U := by
    rintro _ ⟨s, rfl⟩
    refine ⟨x, ?_⟩
    change U x = G (q s)
    rw [show q s = z from Y.fromSpecResidueField_apply z s]
    exact hz.symm
  let v := IsOpenImmersion.lift U (q ≫ G) hRange
  have hv : v ≫ U = q ≫ G := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨t, ht⟩ := exists_parameterLift_of_disjointTriplePoint (L := L) hn hm h v q hv
  let s : Spec (Y.residueField z) := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨t s, (U).isOpenEmbedding.injective ?_⟩
  have ht' : j (t s) = v s := congrArg (fun f : Spec (Y.residueField z) ⟶ _ ↦ f s) ht
  have hv' : U (v s) = G (q s) := congrArg (fun f : Spec (Y.residueField z) ⟶ _ ↦ f s) hv
  rw [ht', hv', show q s = z from Y.fromSpecResidueField_apply z s]
  exact hz

variable [Algebra ℚ K]

/-- The actual restriction of the union graph to the three column charts
is the affine parameter space with its stated coordinate embedding. -/
theorem exists_curvilinearGraphRestrictionIso :
    ∃ e : Spec (CommRingCat.of Params) ≅ CurvilinearGraphRestriction K hn hm h,
      e.hom ≫ pullback.fst _ _ = j := by
  obtain ⟨a, hClosed, ha⟩ := exists_curvilinearParameterIntoGraphRestriction K hn hm h
  let f := pullback.fst U (G).imageι
  have hSubset : U ⁻¹' closure (Set.range G) ⊆ Set.range j := by
    rw [(U).isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage (U).continuous]
    exact (closure_mono (preimage_disjointGraph_subset_parameterRange K hn hm h)).trans
      ((j).isClosedEmbedding.isClosed_range.closure_eq.le)
  let hSurj : Surjective a := by
    constructor
    intro x
    have hx : f x ∈ U ⁻¹' closure (Set.range G) := by
      change U (f x) ∈ closure (Set.range G)
      rw [← range_globalUnionGraphClosure K hn hm h]
      refine ⟨pullback.snd U (G).imageι x, ?_⟩
      exact congrArg (fun q : CurvilinearGraphRestriction K hn hm h ⟶ _ ↦ q x)
        (pullback.condition (f := U) (g := (G).imageι)).symm
    obtain ⟨p, hp⟩ := hSubset hx
    refine ⟨p, f.isClosedEmbedding.injective ?_⟩
    exact (congrArg (fun q : Spec (CommRingCat.of Params) ⟶ _ ↦ q p) ha).trans hp
  let hReduced : IsReduced (globalUnionGraphClosure K hn hm h) :=
    isReduced_globalUnionGraphClosure K hn hm h
  let hReducedChart : IsReduced (CurvilinearGraphRestriction K hn hm h) :=
    isReduced_of_isOpenImmersion (pullback.snd U (G).imageι)
  let hIso : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  exact ⟨asIso a, ha⟩

end QtSelection.Geometry.Column
