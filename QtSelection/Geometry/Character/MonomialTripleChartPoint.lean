import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.TripleChartOpen
import QtSelection.Geometry.Replication.ActualTangentSubmodule
import QtSelection.Geometry.Column.ColumnMonomialPoint

/-!
# The monomial point in the triple Hilbert chart

The three named diagram evaluations give the coefficient-field point of
the precise Ferrers chart used for the union graph.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Replication Algebra.TensorProduct
open Column (monomialChartPointOfCard monomialChartPointOfCard_ideal)
open QuadraticChart (PlaneVar)

universe u

set_option maxSynthPendingDepth 4

/-- The named Ferrers index after writing the size with the given equality. -/
abbrev monomialFerrersIndexOfCard {r : ℕ} (μ : YoungDiagram) (hr : μ.card = r) :
    FerrersIndex.{u} r := ⟨⟨μ, hr⟩⟩

variable (K : Type u) [Field K] {n m : ℕ} (D : Role → YoungDiagram)
  (h : GraphDiagramSizes D n m)

local notation "L" => monomialFerrersIndexOfCard (D Role.left) (And.left h)
local notation "M" => monomialFerrersIndexOfCard (D Role.right) (And.left (And.right h))
local notation "N" => monomialFerrersIndexOfCard (D Role.output) (And.right (And.right h))

/-- Evaluate the three factors of the affine triple Hilbert chart at their
named monomial ideals. -/
def monomialTripleChartPoint : TripleChartRing K L M N →ₐ[K] K :=
  productMap (productMap (monomialChartPointOfCard K (D .left) h.1)
    (monomialChartPointOfCard K (D .right) h.2.1))
    (monomialChartPointOfCard K (D .output) h.2.2)

private theorem chartAffineFamily_monomialChartPointOfCard
    {r : ℕ} (μ : YoungDiagram) (hm : μ.card = r) (c : Fintype.card (ULift.{u} (Fin r)) = r) :
    chartAffineFamily (monomialChartPointOfCard K μ hm) c =
      (hm ▸ namedDiagramAffineFamily K μ : AffineFamily PlaneVar K r) := by
  subst r
  apply AffineFamily.ext
  exact monomialChartPointOfCard_ideal K μ rfl

/-- The two affine family descriptions of a point of the Hilbert product agree. -/
theorem familyTriplePoint_eq_familyTripleToFerrers
    {R : Type u} [CommRing R] [Algebra K R] (hn : 0 < n) (hm : 0 < m)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R (n + m)) :
    familyTriplePoint (S := K) hn hm (Nat.add_pos_left hn m) F G H =
      familyTripleToFerrers (S := K) hn hm F G H := by
  apply pullback.hom_ext
  · rw [familyTriplePoint_fst, familyTripleToFerrers_fst]
    apply pullback.hom_ext
    · rw [familyInputPair_fst, familyPairToFerrers_fst]
    · rw [familyInputPair_snd, familyPairToFerrers_snd]
  · rw [familyTriplePoint_snd, familyTripleToFerrers_snd]

/-- The exact monomial ambient point factors through its three canonical
Ferrers charts, with the indicated coordinate evaluation. -/
theorem monomialTripleChartPoint_factor (hn : 0 < n) (hm : 0 < m) :
    Spec.map (CommRingCat.ofHom (monomialTripleChartPoint K D h).toRingHom) ≫
      chartTripleInclusion K L M N hn hm (Nat.add_pos_left hn m) =
    globalGraphMonomialPoint K D hn hm h := by
  rw [specMap_chartTripleInclusion]
  simp only [monomialTripleChartPoint, productMap_left, productMap_right,
    chartAffineFamily_monomialChartPointOfCard,
    familyTriplePoint_eq_familyTripleToFerrers, globalGraphMonomialPoint]

end QtSelection.Geometry.Character
