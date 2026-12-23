import QtSelection.Geometry.HamiltonianFlow.YFixedRowPolynomial
import QtSelection.Geometry.RowPolynomial.MonomialRows
import QtSelection.Geometry.RowPolynomial.ParticleRelations
import QtSelection.Geometry.RowPolynomial.LocalShape

/-!
# The canonical rows at the actual monomial Ferrers point
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart MonomialChart.Atlas MonomialChart.Representable Replication RowPolynomials

variable (μ : YoungDiagram) (hμ : 0 < μ.card)

local notation "D" => diagramFerrersIndex μ
local notation "p" => monomialChartPoint ℂ μ
local notation "P" => pointOfHom p
local notation "rows" => monomialUniversalRows μ ℂ
local notation "ev" => monomialRowCoefficientsZero μ ℂ

include hμ in
/-- The recovered row polynomial at a monomial point is the appropriate
pure power of the horizontal coordinate. -/
theorem ferrersRowPolynomial_monomial (i : ℕ) :
    ferrersRowPolynomial D P i = Polynomial.X ^ μ.rowLen i := by
  have hStable := matrixPoint_ideal_yStable_of_chartFixed p
    (fun t ↦ monomialChartPoint_comp_chartScale ℂ μ 1 t)
  let R := (rows).map (ev).toRingHom
  have hR (i : ℕ) : R.polynomial i = (Polynomial.X : ℂ[X]) ^ μ.rowLen i :=
    monomialUniversalRows_polynomial_zeroCoefficients μ ℂ i
  obtain ⟨j, hj⟩ := ferrersWords_hasOne hμ D
  have hI : (P).toOperators.ideal = R.namedIdeal := by
    change (homEquivChartIdeal p).val = R.namedIdeal
    rw [← zeroCoefficients_comp_monomialUniversalRowChartPoint μ ℂ hμ,
      homEquivChartIdeal_comp _ _ hj, monomialUniversalRowChartPoint_ideal, ← namedIdeal_map]
  have hPow : planeRow i ((Polynomial.X : ℂ[X]) ^ μ.rowLen i) ∈ (P).toOperators.ideal := by
    rw [hI, ← hR]
    exact R.aeval_X_x_mul_X_y_pow_mem_namedIdeal i
  have hDiv := (planeRow_mem_iff_ferrersRowPolynomial_dvd D P hStable i _).mp hPow
  have hMonic := (ferrersRowPolynomial_monicDegreeEq D P i).monic
  have hDegree : (ferrersRowPolynomial D P i).natDegree = μ.rowLen i :=
    (ferrersRowPolynomial_monicDegreeEq D P i).natDegree
  have hle : ((Polynomial.X : ℂ[X]) ^ μ.rowLen i).natDegree ≤ (ferrersRowPolynomial D P i).natDegree := by
    rw [Polynomial.natDegree_X_pow, hDegree]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hMonic (Polynomial.monic_X_pow _) hDiv hle).symm

include hμ in
/-- All centres in a row chart reconstructed at a nonempty monomial
point are at the origin. -/
theorem centres_rowPolynomialsOfFixedChart_monomial_subset_zero :
    (rowPolynomialsOfFixedChart D P (matrixPoint_ideal_yStable_of_chartFixed p
      (fun t ↦ monomialChartPoint_comp_chartScale ℂ μ 1 t))).centres ⊆ {0} := by
  classical
  intro z hz
  rw [RowPolynomials.mem_centres] at hz
  change Polynomial.IsRoot (ferrersRowPolynomial D P 0) z at hz
  rw [ferrersRowPolynomial_monomial μ hμ] at hz
  change Polynomial.eval z ((Polynomial.X : ℂ[X]) ^ μ.rowLen 0) = 0 at hz
  rw [Polynomial.eval_pow, Polynomial.eval_X] at hz
  exact Finset.mem_singleton.mpr (by by_contra hn; exact pow_ne_zero _ hn hz)

end QtSelection.Geometry.HamiltonianFlow
