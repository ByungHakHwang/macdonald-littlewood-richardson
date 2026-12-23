import Mathlib.Analysis.Complex.Basic
import QtSelection.Geometry.MonomialChart.Representable.Scaling

/-!
# Vertical homogeneity of coordinates in a fixed Ferrers chart
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart MonomialChart.Representable MvPolynomial
open QuadraticChart (Plane PlaneVar)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → ℕ × ℕ}

private theorem namedChartPlaneScale_y_word (t : ℂˣ) (a b : ℕ) :
    namedChartPlaneScale (1 : ℂˣ) t (word (a, b)) = (t : ℂ) ^ b • word (a, b) := by
  simp only [namedChartPlaneScale, word, map_mul, map_pow, aeval_X, Units.val_one,
    map_one, one_mul, mul_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact mul_left_comm _ _ _

/-- In a vertically invariant plane ideal, a monomial can involve only the
same vertical degree in its normal form in a basis of words. -/
theorem wordOrbit_coord_eq_zero_of_yStable (P : MatrixPoint ℂ W)
    (hStable : ∀ t : ℂˣ, Set.MapsTo (namedChartPlaneScale 1 t)
      (P.toOperators.ideal : Set (Plane (R := ℂ))) P.toOperators.ideal)
    (a b : ℕ) (j : ι) (hj : b ≠ (W j).2) :
    P.toOperators.orbit (word (a, b)) j = 0 := by
  classical
  let c := P.toOperators.orbit (word (a, b))
  let q : Plane (R := ℂ) := word (a, b) - ∑ i, c i • word (W i)
  have hSum (r : ι → ℂ) (k : ι) :
      (∑ i, r i • Pi.basisFun ℂ ι i) k = r k := by
    simp [Pi.basisFun_apply, Pi.single_apply, mul_ite]
  have hQ : q ∈ P.toOperators.ideal := by
    apply (P.toOperators.mem_ideal_iff_orbit_eq_zero q).mpr
    funext k
    change P.toOperators.orbit (word (a, b) - ∑ i, c i • word (W i)) k = 0
    simp only [map_sub, map_sum, map_smul, Operators.orbit_word, Pi.sub_apply,
      hSum, sub_self, c]
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  have hz := (P.toOperators.mem_ideal_iff_orbit_eq_zero _).mp (hStable t hQ)
  have hAt := congrFun hz j
  have hWords (w : ℕ × ℕ) := namedChartPlaneScale_y_word t w.1 w.2
  have hEq : (2 : ℂ) ^ b * c j = (2 : ℂ) ^ (W j).2 * c j := by
    change P.toOperators.orbit (namedChartPlaneScale 1 t
      (word (a, b) - ∑ i, c i • word (W i))) j = 0 at hAt
    simp only [map_sub, map_sum, map_smul, namedChartPlaneScale_y_word t a b, hWords, smul_smul,
      Operators.orbit_word, Pi.sub_apply, Pi.smul_apply, hSum, sub_eq_zero] at hAt
    change (t : ℂ) ^ b * c j = c j * (t : ℂ) ^ (W j).2 at hAt
    exact hAt.trans (mul_comm _ _)
  have hPower : (2 : ℂ) ^ b ≠ (2 : ℂ) ^ (W j).2 := by
    intro he
    have hre : (2 : ℝ) ^ b = (2 : ℝ) ^ (W j).2 := by exact_mod_cast he
    exact hj ((pow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)) hre)
  exact (mul_eq_zero.mp (show ((2 : ℂ) ^ b - (2 : ℂ) ^ (W j).2) * c j = 0 by
    rw [sub_mul, hEq, sub_self])).resolve_left (sub_ne_zero.mpr hPower)

/-- A chart point fixed by vertical scaling defines an ideal invariant under
that scaling in the plane. -/
theorem matrixPoint_ideal_yStable_of_chartFixed
    (e : CoordinateRing ℂ W →ₐ[ℂ] ℂ)
    (hFixed : ∀ t : ℂˣ, e.comp (chartScale ℂ W 1 t) = e) :
    ∀ t : ℂˣ, Set.MapsTo (namedChartPlaneScale 1 t)
      ((pointOfHom e).toOperators.ideal : Set (Plane (R := ℂ))) (pointOfHom e).toOperators.ideal := by
  intro t f hf
  let P := pointOfHom e
  have hp := (pointOfHom_comp_chartScale ℂ W e 1 t).symm.trans (congrArg pointOfHom (hFixed t))
  have hP : P.rescaleChart 1 t = P := by
    simpa only [Algebra.algebraMap_self, RingHom.toMonoidHom_id, Units.map_id, MonoidHom.id_apply] using hp
  have hI := rescaleChartOperators_ideal P.toOperators 1 t
  have hOps : rescaleChartOperators P.toOperators 1 t = P.toOperators := by
    rw [← MatrixPoint.equivOperators.apply_symm_apply (rescaleChartOperators P.toOperators 1 t)]
    change (P.rescaleChart 1 t).toOperators = _
    rw [hP]
  rw [hOps] at hI
  change f ∈ P.toOperators.ideal at hf
  rw [hI] at hf
  exact hf

end QtSelection.Geometry.HamiltonianFlow
