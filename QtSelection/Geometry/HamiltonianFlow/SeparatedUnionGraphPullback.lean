import QtSelection.Geometry.HamiltonianFlow.SeparatedUnionGraphPointwise
import QtSelection.Geometry.HamiltonianFlow.SpecPointPullback

/-!
# The graph of disjoint union on separated support blocks

On the separation open, the preimage of the total disjoint-union graph
is the product of the two disjoint-union graphs restricted to that open.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.HamiltonianFlow

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] (n m n' m' : ℕ)

local notation "L" => unionGraphLengths n m
local notation "R" => unionGraphLengths n' m'
local notation "V" => separatedHilbertToTwoTriples S L R
local notation "D" => hilbertUnionGraphProductMap S n m n' m'
local notation "M" => separatedUnionGraphAmbient S n m n' m'
local notation "G" => hilbertUnionGraphMap S (n + n') (m + m')

/-- The restriction of the product of the two disjoint graphs to the separation open. -/
abbrev separatedDisjointGraphs : Scheme.{u} :=
  pullback V D

private theorem exists_totalGraphFactor :
    ∃ f : separatedDisjointGraphs S n m n' m' ⟶
        (hilbertDisjointPairOpen S (n + n') (m + m') : Scheme),
      f ≫ G = pullback.fst _ _ ≫ M := by
  apply exists_factor_of_specPoints
  intro A w
  let x := w ≫ pullback.fst V D
  apply (separatedUnionGraph_factor_iff S n m n' m' x).mpr
  refine ⟨w ≫ pullback.snd _ _, ?_⟩
  rw [Category.assoc, ← pullback.condition]
  exact (Category.assoc _ _ _).symm

/-- The separated product of graphs maps to the total disjoint-union graph. -/
def separatedDisjointGraphsToTotal :
    separatedDisjointGraphs S n m n' m' ⟶
      (hilbertDisjointPairOpen S (n + n') (m + m') : Scheme) :=
  Classical.choose (exists_totalGraphFactor S n m n' m')

@[reassoc]
theorem separatedDisjointGraphsToTotal_comm :
    separatedDisjointGraphsToTotal S n m n' m' ≫ G =
      pullback.fst _ _ ≫ M :=
  Classical.choose_spec (exists_totalGraphFactor S n m n' m')

/-- The product of the disjoint graphs, restricted to the separation open,
is the cartesian pullback of the total disjoint graph. -/
theorem separatedDisjointGraphs_isPullback :
    IsPullback (pullback.fst V D)
      (separatedDisjointGraphsToTotal S n m n' m')
      M G := by
  apply isPullback_of_specPoints _ _ _ _ (separatedDisjointGraphsToTotal_comm S n m n' m').symm
  intro A x y hxy
  obtain ⟨p, hp⟩ := (separatedUnionGraph_factor_iff S n m n' m' x).mp ⟨y, hxy.symm⟩
  let z := pullback.lift x p hp.symm
  have hz : z ≫ pullback.fst _ _ = x := pullback.lift_fst _ _ _
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · apply (cancel_mono G).mp
    rw [Category.assoc, separatedDisjointGraphsToTotal_comm, ← Category.assoc, hz, hxy]
  · intro z' hz'
    apply pullback.hom_ext
    · exact hz'.1.trans hz.symm
    · apply (cancel_mono D).mp
      simp only [Category.assoc, ← pullback.condition,
        ← Category.assoc z', ← Category.assoc z, hz'.1, hz]

end QtSelection.Geometry.MonomialChart.Atlas
