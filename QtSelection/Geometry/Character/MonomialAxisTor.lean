import QtSelection.Geometry.Character.MonomialAxisTensorComplex
import QtSelection.Geometry.Character.KoszulTorComparison

/-!
# Tor computes the actual monomial axis Koszul homology
-/

noncomputable section


open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Koszul

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev labels (n : ℕ) : Type := OrderedLabel.{0} n
local notation "L" => labels μ.card
local notation "A" => monomialChartLocalRing K μ
local notation "B" => monomialOrderedLocalRing K μ
local notation "eqs" => monomialAxisLocalEquations K μ
local notation "H" => monomialAxisKoszulComplex K μ

local instance : Algebra A K := monomialChartLocalPointAlgebra K μ
/-- Tor over the Hilbert local ring is the actual fibre Koszul homology. -/
def monomialAxisLocalTorIso [Module.Projective A B] (axis : Bool)
    (ha : IsWeaklyRegular B (List.ofFn (eqs axis))) (p : ℕ) :=
  scalarTorIsoLinearChainHomology A K (H axis) (eqs axis) ha
    (monomialAxisLocalTensorComplexIso K μ axis) p

/-- The actual Tor isomorphism equipped with equivariance for one label permutation. -/
def monomialAxisLocalTorComparisonAtLabel [Module.Projective A B] (hμ : 0 < μ.card) (axis : Bool)
    (ha : IsWeaklyRegular B (List.ofFn (eqs axis))) (p : ℕ) (σ : Equiv.Perm L) :=
  let comparison := monomialAxisLocalTensorComparisonAtLabel K μ hμ axis σ
  scalarTorIsoLinearChainHomologyWithRelabel A K (H axis) (eqs axis) ha comparison.val
    (monomialOrderedLocalRelabel K μ σ) σ (monomialAxisLocalEquations_relabel K μ axis σ)
    (monomialAxisKoszulAction K μ hμ 1 1 axis σ) comparison.property p

end QtSelection.Geometry.Character
