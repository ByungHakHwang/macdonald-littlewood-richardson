import QtSelection.Geometry.HamiltonianFlow.FerrersRowObservables
import QtSelection.Geometry.HamiltonianFlow.TranslationCurve
import QtSelection.Geometry.HamiltonianFlow.YFixedGraphRows
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The actual row-coordinate differential on the fixed union graph
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas MonomialChart.Representable Character RowPolynomials

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

variable {n m : ℕ} (D : FerrersIndex.{0} n) (E : FerrersIndex.{0} m) (F : FerrersIndex.{0} (n + m))

local notation "𝒜" => TripleChartRing ℂ D E F
local notation "L" => (hilbertTripleChartLeft (K := ℂ) (A := CoordinateRing ℂ (ferrersWords D))
  (B := CoordinateRing ℂ (ferrersWords E)) (C := CoordinateRing ℂ (ferrersWords F)))
local notation "R" => (hilbertTripleChartRight (K := ℂ) (A := CoordinateRing ℂ (ferrersWords D))
  (B := CoordinateRing ℂ (ferrersWords E)) (C := CoordinateRing ℂ (ferrersWords F)))
local notation "O" => (hilbertTripleChartOutput (K := ℂ) (A := CoordinateRing ℂ (ferrersWords D))
  (B := CoordinateRing ℂ (ferrersWords E)) (C := CoordinateRing ℂ (ferrersWords F)))

/-- The row index of the fixed triple Ferrers chart. -/
abbrev TripleFerrersRowIndex :=
  RowTriple.Index (D.down.val.colLen 0) (E.down.val.colLen 0) (F.down.val.colLen 0)

/-- The prescribed degrees of the monic rows. -/
def tripleFerrersRowDegree : TripleFerrersRowIndex D E F → ℕ
  | .inl i => D.down.val.rowLen i
  | .inr (.inl i) => E.down.val.rowLen i
  | .inr (.inr i) => F.down.val.rowLen i

/-- Each row coefficient of the triple is measured by one regular function. -/
def tripleFerrersRowCoeffObservable : (Σ j, Fin (tripleFerrersRowDegree D E F j)) → 𝒜
  | ⟨.inl i, a⟩ => L (ferrersRowCoeffObservable D i a)
  | ⟨.inr (.inl i), a⟩ => R (ferrersRowCoeffObservable E i a)
  | ⟨.inr (.inr i), a⟩ => O (ferrersRowCoeffObservable F i a)

variable (e : TripleChartRing ℂ D E F →ₐ[ℂ] ℂ)
variable (hf : ∀ t : ℂˣ, ∀ a, e (tripleChartScale ℂ D E F 1 t a) = e a)

/-- The degrees of the actual reconstructed rows are the prescribed ones. -/
theorem fixedTripleRows_degree (i : TripleFerrersRowIndex D E F) :
    (RowTriple.polynomial (fixedTripleRowsLeft D E F e hf) (fixedTripleRowsRight D E F e hf)
      (fixedTripleRowsOutput D E F e hf) i).natDegree = tripleFerrersRowDegree D E F i := by
  rcases i with i | i | i
  · exact (ferrersRowPolynomial_monicDegreeEq D (pointOfHom (e.comp L)) i).natDegree
  · exact (ferrersRowPolynomial_monicDegreeEq E (pointOfHom (e.comp R)) i).natDegree
  · exact (ferrersRowPolynomial_monicDegreeEq F (pointOfHom (e.comp O)) i).natDegree

/-- All regular row observables give the coordinates of the reconstructed row triple. -/
theorem fixedTripleRows_evalRowObservable :
    (fun k ↦ e (tripleFerrersRowCoeffObservable D E F k)) =
      RowTriple.coefficientPoint (fixedTripleRowsLeft D E F e hf) (fixedTripleRowsRight D E F e hf)
        (fixedTripleRowsOutput D E F e hf) (tripleFerrersRowDegree D E F) := by
  funext k
  rcases k with ⟨i | i | i, a⟩
  · exact eval_ferrersRowCoeffObservable D (e.comp L) i a a.isLt
  · exact eval_ferrersRowCoeffObservable E (e.comp R) i a a.isLt
  · exact eval_ferrersRowCoeffObservable F (e.comp O) i a a.isLt

end QtSelection.Geometry.HamiltonianFlow
