import QtSelection.Geometry.GraphOpenClosure
import QtSelection.Geometry.MonomialChart.Atlas.HilbertProperties
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.Global

/-!
# The global plane Hilbert union graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

/-- The product of the two Hilbert schemes carrying the input families. -/
abbrev inputPair : Scheme.{u} :=
  pullback (ferrersToBase S hn) (ferrersToBase S hm)

/-- The structural morphism of the product of the input schemes. -/
abbrev inputPairToBase : inputPair S hn hm ⟶ Spec (CommRingCat.of S) :=
  pullback.fst _ _ ≫ ferrersToBase S hn

/-- The relative product of the two input schemes with the output scheme. -/
abbrev unionGraphAmbient (h : 0 < n + m) : Scheme.{u} :=
  pullback (inputPairToBase S hn hm) (ferrersToBase S h)

/-- The graph of disjoint union in the product of the three Hilbert schemes. -/
def globalUnionGraphMap (h : 0 < n + m) :
    (disjointPairOpen S hn hm : Scheme) ⟶ unionGraphAmbient S hn hm h :=
  pullback.lift (disjointPairOpen S hn hm).ι (globalUnionToFerrers S hn hm h)
    (globalUnionToFerrers_over_base S hn hm h).symm

@[reassoc (attr := simp)]
theorem globalUnionGraphMap_fst (h : 0 < n + m) :
    globalUnionGraphMap S hn hm h ≫ pullback.fst _ _ = (disjointPairOpen S hn hm).ι :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem globalUnionGraphMap_snd (h : 0 < n + m) :
    globalUnionGraphMap S hn hm h ≫ pullback.snd _ _ = globalUnionToFerrers S hn hm h :=
  pullback.lift_snd _ _ _

instance (h : 0 < n + m) : Mono (globalUnionGraphMap S hn hm h) := by
  constructor
  intro Z a b hab
  apply (cancel_mono (disjointPairOpen S hn hm).ι).mp
  simpa only [Category.assoc, globalUnionGraphMap_fst] using
    congrArg (fun k ↦ k ≫ pullback.fst _ _) hab

private instance [IsNoetherianRing S] : IsNoetherian (inputPair S hn hm) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (inputPairToBase S hn hm)
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (inputPairToBase S hn hm)

instance [IsNoetherianRing S] (h : 0 < n + m) : QuasiCompact (globalUnionGraphMap S hn hm h) := by
  let : NoetherianSpace (disjointPairOpen S hn hm : Scheme) :=
    noetherianSpace_iff_isCompact.mpr (fun _ ↦
      (disjointPairOpen S hn hm).ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
        (NoetherianSpace.isCompact _))
  infer_instance

/-- The scheme-theoretic closure of the actual global disjoint-union graph. -/
abbrev globalUnionGraphClosure (h : 0 < n + m) : Scheme.{u} :=
  (globalUnionGraphMap S hn hm h).image

/-- The graph closure contains exactly the topological closure of the
disjoint-union graph on its underlying space. -/
theorem range_globalUnionGraphClosure [IsNoetherianRing S] (h : 0 < n + m) :
    Set.range (globalUnionGraphMap S hn hm h).imageι =
      closure (Set.range (globalUnionGraphMap S hn hm h)) := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]

end QtSelection.Geometry.MonomialChart.Atlas
