import QtSelection.Geometry.HamiltonianFlow.YFixedSingleRows
import QtSelection.Geometry.HamiltonianFlow.TripleChartTraceScaling

/-!
# Actual row charts along vertically fixed points of the union graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart MonomialChart.Atlas MonomialChart.Representable Character RowPolynomials

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

section Triple

variable {n m : ℕ} (D : FerrersIndex.{0} n) (E : FerrersIndex.{0} m) (F : FerrersIndex.{0} (n + m))

local notation "L" => (hilbertTripleChartLeft (K := ℂ) (A := CoordinateRing ℂ (ferrersWords D))
  (B := CoordinateRing ℂ (ferrersWords E)) (C := CoordinateRing ℂ (ferrersWords F)))
local notation "R" => (hilbertTripleChartRight (K := ℂ) (A := CoordinateRing ℂ (ferrersWords D))
  (B := CoordinateRing ℂ (ferrersWords E)) (C := CoordinateRing ℂ (ferrersWords F)))
local notation "O" => (hilbertTripleChartOutput (K := ℂ) (A := CoordinateRing ℂ (ferrersWords D))
  (B := CoordinateRing ℂ (ferrersWords E)) (C := CoordinateRing ℂ (ferrersWords F)))

variable (e : TripleChartRing ℂ D E F →ₐ[ℂ] ℂ)
variable (hf : ∀ t : ℂˣ, ∀ a, e (tripleChartScale ℂ D E F 1 t a) = e a)

include hf in
/-- Vertical fixedness restricts to the left factor. -/
theorem tripleFixed_restrict_left (t : ℂˣ) :
    (e.comp L).comp (chartScale ℂ (ferrersWords D) 1 t) = e.comp L := by
  apply AlgHom.ext
  intro a
  exact (congrArg e (tripleScale_left D E F 1 t a)).symm.trans (hf t (L a))

include hf in
/-- Vertical fixedness restricts to the right factor. -/
theorem tripleFixed_restrict_right (t : ℂˣ) :
    (e.comp R).comp (chartScale ℂ (ferrersWords E) 1 t) = e.comp R := by
  apply AlgHom.ext
  intro a
  exact (congrArg e (tripleScale_right D E F 1 t a)).symm.trans (hf t (R a))

include hf in
/-- Vertical fixedness restricts to the output factor. -/
theorem tripleFixed_restrict_output (t : ℂˣ) :
    (e.comp O).comp (chartScale ℂ (ferrersWords F) 1 t) = e.comp O := by
  apply AlgHom.ext
  intro a
  exact (congrArg e (tripleScale_output D E F 1 t a)).symm.trans (hf t (O a))

/-- The left row chart of the fixed triple. -/
abbrev fixedTripleRowsLeft := fixedChartRows D (e.comp L) (tripleFixed_restrict_left D E F e hf)
/-- The right row chart of the fixed triple. -/
abbrev fixedTripleRowsRight := fixedChartRows E (e.comp R) (tripleFixed_restrict_right D E F e hf)
/-- The output row chart of the fixed triple. -/
abbrev fixedTripleRowsOutput := fixedChartRows F (e.comp O) (tripleFixed_restrict_output D E F e hf)

end Triple

end QtSelection.Geometry.HamiltonianFlow
