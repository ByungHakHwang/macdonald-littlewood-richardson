import QtSelection.Geometry.HamiltonianFlow.HilbertUnionGraph
import QtSelection.Geometry.MonomialChart.Atlas.Smooth

/-!
# Smoothness of the union graph with an empty input
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] (n m : ℕ)

private theorem openGraph_isClosedImmersion_of_isIso {U X Y S : Scheme.{u}} [Y.IsSeparated]
    (i : U ⟶ X) [IsIso i] (s : X ⟶ S) (t : Y ⟶ S) (g : U ⟶ Y)
    (h : i ≫ s = g ≫ t) : IsClosedImmersion (QtSelection.Geometry.openGraph i s t g h) := by
  let c : U ⟶ pullback (i ≫ s) t := pullback.lift (𝟙 U) g (by simpa using h)
  let : IsClosedImmersion c :=
    QtSelection.Geometry.relativeGraph_isClosedImmersion (i ≫ s) t g h
  have hComp := QtSelection.Geometry.graphOnDomain_comp_graphDomainMap i s t g h
  let : IsIso (QtSelection.Geometry.graphDomainMap i s t) := by
    unfold QtSelection.Geometry.graphDomainMap
    infer_instance
  rw [← hComp]
  exact IsClosedImmersion.comp c (QtSelection.Geometry.graphDomainMap i s t)

private theorem graph_isClosedImmersion
    [IsIso (hilbertDisjointPairOpen K n m).ι] : IsClosedImmersion (hilbertUnionGraphMap K n m) := by
  let : (hilbertScheme K (n + m)).IsSeparated := ⟨by
    rw [← terminal.comp_from (hilbertToBase K (n + m))]
    infer_instance⟩
  exact openGraph_isClosedImmersion_of_isIso (hilbertDisjointPairOpen K n m).ι
    (hilbertInputPairToBase K n m) (hilbertToBase K (n + m)) (hilbertDisjointUnion K n m)
    (hilbertDisjointUnion_over_base K n m).symm

private theorem disjointPairOpen_ι_isIso_of_empty (h : n = 0 ∨ m = 0) :
    IsIso (hilbertDisjointPairOpen K n m).ι := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  rw [Scheme.Opens.opensRange_ι]
  rcases h with h | h
  · subst n
    cases m <;> rfl
  · subst m
    rfl

/-- With an empty input, the disjoint union graph is already closed. -/
theorem isClosedImmersion_hilbertUnionGraph_of_empty (h : n = 0 ∨ m = 0) :
    IsClosedImmersion (hilbertUnionGraphMap K n m) := by
  let := disjointPairOpen_ι_isIso_of_empty K n m h
  exact graph_isClosedImmersion K n m

/-- A graph with one empty input is smooth over a characteristic-zero field. -/
theorem smooth_hilbertUnionGraph_of_empty [Algebra ℚ K] (h : n = 0 ∨ m = 0) :
    Smooth (hilbertUnionGraphClosureToBase K n m) := by
  let i := (hilbertDisjointPairOpen K n m).ι
  let : IsIso i := disjointPairOpen_ι_isIso_of_empty K n m h
  let f := hilbertUnionGraphMap K n m
  let : IsClosedImmersion f := isClosedImmersion_hilbertUnionGraph_of_empty K n m h
  let b := hilbertUnionGraphClosureToBase K n m
  have hb : f.toImage ≫ b = i ≫ hilbertInputPairToBase K n m := by
    change f.toImage ≫ f.imageι ≫ hilbertTripleToBase K n m (n + m) = _
    rw [← Category.assoc f.toImage, Scheme.Hom.toImage_imageι]
    change f ≫ pullback.fst _ _ ≫ hilbertInputPairToBase K n m = _
    rw [← Category.assoc f, hilbertUnionGraphMap_fst]
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) f.toImage b).mp
  rw [hb]
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
