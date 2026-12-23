import QtSelection.Geometry.HamiltonianFlow.YFixedRowPolynomial
import QtSelection.Geometry.RowPolynomial.AtlasCycle

/-!
# The actual ideal and row family at a vertically fixed Ferrers point
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart MonomialChart.Atlas MonomialChart.Representable
open QuadraticChart (Plane PlaneVar)
open RowPolynomials

private def namedRowPlaneEquiv : Plane (R := ℂ) ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (namedPlaneEquiv ℂ).symm.trans (planeEquiv ℂ)

private theorem namedRowPlaneEquiv_planeRow (i : ℕ) (p : ℂ[X]) :
    namedRowPlaneEquiv (planeRow i p) = Polynomial.monomial i p := by
  let e := namedRowPlaneEquiv.symm
  have hX : e (Polynomial.C Polynomial.X) = (MvPolynomial.X PlaneVar.x : Plane (R := ℂ)) := by
    change namedPlaneEquiv ℂ ((planeEquiv ℂ).symm (Polynomial.C Polynomial.X)) = _
    rw [← planeEquiv_X_zero (R := ℂ), AlgEquiv.symm_apply_apply, namedPlaneEquiv_X_zero]
  have hY : e Polynomial.X = (MvPolynomial.X PlaneVar.y : Plane (R := ℂ)) := by
    change namedPlaneEquiv ℂ ((planeEquiv ℂ).symm Polynomial.X) = _
    rw [← planeEquiv_X_one (R := ℂ), AlgEquiv.symm_apply_apply, namedPlaneEquiv_X_one]
  have hCoeff (q : ℂ[X]) : e (Polynomial.C q) =
      Polynomial.aeval (MvPolynomial.X PlaneVar.x : Plane (R := ℂ)) q := by
    have h : e.toAlgHom.comp (Polynomial.CAlgHom : ℂ[X] →ₐ[ℂ] Polynomial (Polynomial ℂ)) =
        Polynomial.aeval (MvPolynomial.X PlaneVar.x : Plane (R := ℂ)) :=
      Polynomial.algHom_ext (by simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        Polynomial.CAlgHom_apply, Polynomial.aeval_X] using hX)
    exact DFunLike.congr_fun h q
  apply e.injective
  change namedRowPlaneEquiv.symm (namedRowPlaneEquiv _) = e _
  rw [AlgEquiv.symm_apply_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hCoeff, hY]
  rfl

variable {n : ℕ} (D : FerrersIndex n)

local notation "W" => ferrersWords D
local notation "μ" => D.down.val

private theorem orbit_planeRow_eq_zero_of_ne_row (P : MatrixPoint ℂ W)
    (hStable : ∀ t : ℂˣ, Set.MapsTo (namedChartPlaneScale 1 t)
      (P.toOperators.ideal : Set (Plane (R := ℂ))) P.toOperators.ideal)
    (i : ℕ) (p : ℂ[X]) (j : ULift (Fin n)) (hj : i ≠ (W j).2) :
    P.toOperators.orbit (planeRow i p) j = 0 := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  rw [planeRow_sum, map_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [planeRow_C_mul_X_pow, map_smul, Pi.smul_apply,
    wordOrbit_coord_eq_zero_of_yStable P hStable a i j hj, smul_zero]

/-- The canonical row family cuts out exactly the ideal of the actual
vertically fixed Ferrers point. -/
theorem rowPolynomialsOfFixedChart_namedIdeal (P : MatrixPoint ℂ W)
    (hStable : ∀ t : ℂˣ, Set.MapsTo (namedChartPlaneScale 1 t)
      (P.toOperators.ideal : Set (Plane (R := ℂ))) P.toOperators.ideal) :
    (rowPolynomialsOfFixedChart D P hStable).namedIdeal = P.toOperators.ideal := by
  classical
  apply SetLike.ext
  intro f
  let g := namedRowPlaneEquiv f
  have hDecomp : f = ∑ i ∈ Finset.range (g.natDegree + 1), planeRow i (g.coeff i) := by
    apply namedRowPlaneEquiv.injective
    simp only [map_sum, namedRowPlaneEquiv_planeRow]
    exact g.as_sum_range
  change f ∈ (rowPolynomialsOfFixedChart D P hStable).planeIdeal.map (namedPlaneEquiv ℂ).toRingHom ↔ _
  have hMap := Ideal.comap_symm (I := (rowPolynomialsOfFixedChart D P hStable).planeIdeal)
    (namedPlaneEquiv ℂ).toRingEquiv
  change _ = (rowPolynomialsOfFixedChart D P hStable).planeIdeal.map (namedPlaneEquiv ℂ).toRingHom at hMap
  rw [← hMap]
  change (∀ i, ferrersRowPolynomial D P i ∣ g.coeff i) ↔ f ∈ P.toOperators.ideal
  simp only [← planeRow_mem_iff_ferrersRowPolynomial_dvd D P hStable]
  constructor
  · intro h
    rw [hDecomp]
    exact Ideal.sum_mem _ fun i _ ↦ h i
  · intro hf i
    rw [P.toOperators.mem_ideal_iff_orbit_eq_zero] at hf ⊢
    funext j
    by_cases hRow : i = (W j).2
    · rw [hDecomp, map_sum] at hf
      have hEq := congrFun hf j
      change (∑ a ∈ Finset.range (g.natDegree + 1), P.toOperators.orbit (planeRow a (g.coeff a))) j = 0 at hEq
      rw [Finset.sum_apply] at hEq
      rw [Finset.sum_eq_single i] at hEq
      · exact hEq
      · intro k _ hk
        exact orbit_planeRow_eq_zero_of_ne_row D P hStable _ _ _ (fun hz ↦ hk (hz.trans hRow.symm))
      · intro hi
        have hZero := Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (n := i) (by
          have h := not_lt.mp (show ¬i < g.natDegree + 1 from fun hk ↦ hi (Finset.mem_range.mpr hk))
          omega)
        simp [hZero, planeRow]
    · exact orbit_planeRow_eq_zero_of_ne_row D P hStable i _ j hRow

/-- The canonical row polynomials retain every row length of the given
actual Ferrers chart. -/
theorem rowPolynomialsOfFixedChart_degreeDiagram (P : MatrixPoint ℂ W)
    (hStable : ∀ t : ℂˣ, Set.MapsTo (namedChartPlaneScale 1 t)
      (P.toOperators.ideal : Set (Plane (R := ℂ))) P.toOperators.ideal) :
    (rowPolynomialsOfFixedChart D P hStable).degreeDiagram = μ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_degreeDiagram]
  change (j < (ferrersRowPolynomial D P i).natDegree) ↔ _
  have hd : (ferrersRowPolynomial D P i).natDegree = (μ).rowLen i :=
    (ferrersRowPolynomial_monicDegreeEq D P i).natDegree
  rw [hd]

end QtSelection.Geometry.HamiltonianFlow
