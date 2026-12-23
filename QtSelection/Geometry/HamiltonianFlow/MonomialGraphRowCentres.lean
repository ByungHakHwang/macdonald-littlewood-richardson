import QtSelection.Geometry.HamiltonianFlow.MonomialFixedRows
import QtSelection.Geometry.HamiltonianFlow.YFixedGraphRows

/-!
# Starting rows of the fixed monomial triple
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas MonomialChart.Representable Character Replication
open Column (monomialChartPointOfCard)
open Algebra.TensorProduct
open RowPolynomials

set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 4

private theorem centres_fixedChartRows_of_monomialPoint {n : ℕ} (μ : YoungDiagram) (hr : μ.card = n)
    (hn : 0 < n) (e : CoordinateRing ℂ (ferrersWords (monomialFerrersIndexOfCard μ hr)) →ₐ[ℂ] ℂ)
    (he : e = monomialChartPointOfCard ℂ μ hr)
    (hf : ∀ t : ℂˣ, e.comp (chartScale ℂ (ferrersWords (monomialFerrersIndexOfCard μ hr)) 1 t) = e) :
    (fixedChartRows (monomialFerrersIndexOfCard μ hr) e hf).centres ⊆ {0} := by
  subst e
  subst n
  exact centres_rowPolynomialsOfFixedChart_monomial_subset_zero μ hn

variable {n m : ℕ} (D : Role → YoungDiagram) (hs : GraphDiagramSizes D n m)

local notation "L" => monomialFerrersIndexOfCard (D Role.left) (And.left hs)
local notation "R" => monomialFerrersIndexOfCard (D Role.right) (And.left (And.right hs))
local notation "O" => monomialFerrersIndexOfCard (D Role.output) (And.right (And.right hs))
local notation "p" => monomialTripleChartPoint ℂ D hs

/-- The vertically fixed row charts of the actual monomial triple all
start at the same centre, the origin. -/
theorem monomialTripleRows_centres_subset_zero (hn : 0 < n) (hm : 0 < m)
    (hp : ∀ t : ℂˣ, ∀ a, p (tripleChartScale ℂ L R O 1 t a) = p a) :
    tripleCentres (fixedTripleRowsLeft L R O p hp) (fixedTripleRowsRight L R O p hp)
      (fixedTripleRowsOutput L R O p hp) ⊆ {0} := by
  have hL : (p).comp hilbertTripleChartLeft = monomialChartPointOfCard ℂ (D Role.left) hs.1 := by
    change ((productMap (productMap _ _) _).comp includeLeft).comp includeLeft = _
    rw [productMap_left, productMap_left]
  have hR : (p).comp hilbertTripleChartRight = monomialChartPointOfCard ℂ (D Role.right) hs.2.1 := by
    change ((productMap (productMap _ _) _).comp includeLeft).comp includeRight = _
    rw [productMap_left, productMap_right]
  have hO : (p).comp hilbertTripleChartOutput = monomialChartPointOfCard ℂ (D Role.output) hs.2.2 := by
    change (productMap (productMap _ _) _).comp includeRight = _
    rw [productMap_right]
  intro a ha
  rcases (mem_tripleCentres a).mp ha with ha | ha | ha
  · exact centres_fixedChartRows_of_monomialPoint (D Role.left) hs.1 hn _ hL _ ha
  · exact centres_fixedChartRows_of_monomialPoint (D Role.right) hs.2.1 hm _ hR _ ha
  · exact centres_fixedChartRows_of_monomialPoint (D Role.output) hs.2.2 (Nat.add_pos_left hn m) _ hO _ ha

end QtSelection.Geometry.HamiltonianFlow
