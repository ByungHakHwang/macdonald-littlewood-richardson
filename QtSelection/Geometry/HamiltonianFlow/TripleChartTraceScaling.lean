import QtSelection.Geometry.Character.TripleChartTorus
import QtSelection.Geometry.HamiltonianFlow.TripleChartHamiltonian

/-!
# The character of the signed trace form on a triple Ferrers chart
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas MonomialChart.Representable TraceBridge
open Character
open Algebra.TensorProduct
open scoped TensorProduct

universe u

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

section Single

variable {K ι : Type u} [Field K] [Fintype ι] [DecidableEq ι] (W : ι → ℕ × ℕ) (s t : Kˣ)

private def chartXWeight (i j : ι) : Kˣ := s * (wordScale s t (W i))⁻¹ * wordScale s t (W j)
private def chartYWeight (i j : ι) : Kˣ := t * (wordScale s t (W i))⁻¹ * wordScale s t (W j)

private theorem chartScale_coordinateX (i j : ι) :
    chartScale K W s t (coordinateX W i j) = (chartXWeight W s t i j : K) • coordinateX W i j := by
  let T := CoordinateRing K W
  let f := (algebraMap K T).toMonoidHom
  change (pointOfHom (chartScale K W s t)).x i j = _
  rw [← AlgHom.id_comp (chartScale K W s t), pointOfHom_comp_chartScale, MatrixPoint.rescaleChart_x]
  have hMap (e : ℕ × ℕ) : wordScale (Units.map f s) (Units.map f t) e =
      Units.map f (wordScale s t e) := by simp [wordScale]
  change (Units.map f s : T) * (↑((wordScale (Units.map f s) (Units.map f t) (W i))⁻¹) : T) *
    (wordScale (Units.map f s) (Units.map f t) (W j) : T) * coordinateX W i j = _
  rw [hMap, hMap]
  simp only [chartXWeight, Units.coe_map, Units.coe_map_inv, Units.val_mul, Algebra.smul_def, map_mul]
  rfl

private theorem chartScale_coordinateY (i j : ι) :
    chartScale K W s t (coordinateY W i j) = (chartYWeight W s t i j : K) • coordinateY W i j := by
  let T := CoordinateRing K W
  let f := (algebraMap K T).toMonoidHom
  change (pointOfHom (chartScale K W s t)).y i j = _
  rw [← AlgHom.id_comp (chartScale K W s t), pointOfHom_comp_chartScale, MatrixPoint.rescaleChart_y]
  have hMap (e : ℕ × ℕ) : wordScale (Units.map f s) (Units.map f t) e =
      Units.map f (wordScale s t e) := by simp [wordScale]
  change (Units.map f t : T) * (↑((wordScale (Units.map f s) (Units.map f t) (W i))⁻¹) : T) *
    (wordScale (Units.map f s) (Units.map f t) (W j) : T) * coordinateY W i j = _
  rw [hMap, hMap]
  simp only [chartYWeight, Units.coe_map, Units.coe_map_inv, Units.val_mul, Algebra.smul_def, map_mul]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem chartXWeight_mul_chartYWeight (i j : ι) :
    (chartXWeight W s t i j : K) * (chartYWeight W s t j i : K) = (s : K) * (t : K) := by
  rw [← Units.val_mul, ← Units.val_mul]
  congr 1
  simp [chartXWeight, chartYWeight, mul_assoc, mul_left_comm, mul_comm]


/-- A first-coordinate matrix entry has the difference of its column and row
vertical degrees. -/
theorem chartScale_y_coordinateX (i j : ι) :
    chartScale K W 1 t (coordinateX W i j) =
      (t : K) ^ (Int.ofNat (W j).2 - Int.ofNat (W i).2) • coordinateX W i j := by
  rw [chartScale_coordinateX]
  congr 1
  simp [chartXWeight, wordScale, zpow_sub₀ t.ne_zero, div_eq_mul_inv, mul_comm]

/-- A second-coordinate matrix entry has one more vertical degree than the
corresponding first-coordinate matrix entry. -/
theorem chartScale_y_coordinateY (i j : ι) :
    chartScale K W 1 t (coordinateY W i j) =
      (t : K) ^ (1 + Int.ofNat (W j).2 - Int.ofNat (W i).2) • coordinateY W i j := by
  rw [chartScale_coordinateY]
  congr 1
  simp [chartYWeight, wordScale, zpow_sub₀ t.ne_zero, zpow_add₀ t.ne_zero,
    div_eq_mul_inv, mul_assoc, mul_comm]
  exact mul_left_comm _ _ _

/-- An entry of the universal cyclic vector. -/
def coordinateVector (i : ι) : CoordinateRing K W :=
  Ideal.Quotient.mk _ (genericVector K ι i)

/-- The vertical degree of a cyclic vector entry is the negative of its basis word's degree. -/
theorem chartScale_y_coordinateVector (i : ι) :
    chartScale K W 1 t (coordinateVector (K := K) W i) =
      (t : K) ^ (- Int.ofNat (W i).2) • coordinateVector (K := K) W i := by
  let T := CoordinateRing K W
  change (pointOfHom (chartScale K W 1 t)).vector i = _
  rw [← AlgHom.id_comp (chartScale K W 1 t), pointOfHom_comp_chartScale, MatrixPoint.rescaleChart_vector]
  have h : (pointOfHom (AlgHom.id K T)).vector i = coordinateVector (K := K) W i := rfl
  rw [h]
  simp [wordScale, Algebra.smul_def, zpow_neg]
  rw [← map_pow, inv_pow]

end Single

section Triple

variable {K : Type u} [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m)) (s t : Kˣ)

local notation "𝒜" => TripleChartRing K D E F
local notation "L" => (hilbertTripleChartLeft (K := K) (A := CoordinateRing K (ferrersWords D))
  (B := CoordinateRing K (ferrersWords E)) (C := CoordinateRing K (ferrersWords F)))
local notation "R" => (hilbertTripleChartRight (K := K) (A := CoordinateRing K (ferrersWords D))
  (B := CoordinateRing K (ferrersWords E)) (C := CoordinateRing K (ferrersWords F)))
local notation "O" => (hilbertTripleChartOutput (K := K) (A := CoordinateRing K (ferrersWords D))
  (B := CoordinateRing K (ferrersWords E)) (C := CoordinateRing K (ferrersWords F)))
local notation "scale" => tripleChartScale K D E F s t
local notation "signs" => tripleWedgeSign (K := K) D E F
local notation "formX" => tripleWedgeX (K := K) D E F
local notation "formY" => tripleWedgeY (K := K) D E F

local notation "scaleL" => AlgEquiv.toAlgHom (chartScaleEquiv (w := ferrersWords D) s t)
local notation "scaleR" => AlgEquiv.toAlgHom (chartScaleEquiv (w := ferrersWords E) s t)
local notation "scaleO" => AlgEquiv.toAlgHom (chartScaleEquiv (w := ferrersWords F) s t)
local notation "scalePair" => Algebra.TensorProduct.map scaleL scaleR

theorem tripleScale_left (x : CoordinateRing K (ferrersWords D)) :
    scale (L x) = L (chartScale K (ferrersWords D) s t x) := by
  change (Algebra.TensorProduct.map scalePair scaleO)
    ((x ⊗ₜ[K] (1 : CoordinateRing K (ferrersWords E))) ⊗ₜ[K] (1 : CoordinateRing K (ferrersWords F))) = _
  rw [map_tmul, map_tmul, map_one, map_one]
  rfl

theorem tripleScale_right (x : CoordinateRing K (ferrersWords E)) :
    scale (R x) = R (chartScale K (ferrersWords E) s t x) := by
  change (Algebra.TensorProduct.map scalePair scaleO)
    (((1 : CoordinateRing K (ferrersWords D)) ⊗ₜ[K] x) ⊗ₜ[K] (1 : CoordinateRing K (ferrersWords F))) = _
  rw [map_tmul, map_tmul, map_one, map_one]
  rfl

theorem tripleScale_output (x : CoordinateRing K (ferrersWords F)) :
    scale (O x) = O (chartScale K (ferrersWords F) s t x) := by
  change (Algebra.TensorProduct.map scalePair scaleO)
    ((1 : PairRing K D E) ⊗ₜ[K] x) = _
  rw [map_tmul, map_one]
  rfl

private theorem tripleWedge_coordinates_scale (i : TripleWedgeIndex.{u} n m) :
    ∃ a b : K, a * b = (s : K) * (t : K) ∧ scale (formX i) = a • formX i ∧
      scale (formY i) = b • formY i := by
  rcases i with (i | i) | i
  · refine ⟨_, _, chartXWeight_mul_chartYWeight (ferrersWords D) s t i.1 i.2, ?_, ?_⟩
    · simp only [tripleWedgeX, Sum.elim_inl, tripleScale_left, chartScale_coordinateX, map_smul]
    · simp only [tripleWedgeY, Sum.elim_inl, tripleScale_left, chartScale_coordinateY, map_smul]
  · refine ⟨_, _, chartXWeight_mul_chartYWeight (ferrersWords E) s t i.1 i.2, ?_, ?_⟩
    · simp only [tripleWedgeX, Sum.elim_inl, Sum.elim_inr, tripleScale_right, chartScale_coordinateX, map_smul]
    · simp only [tripleWedgeY, Sum.elim_inl, Sum.elim_inr, tripleScale_right, chartScale_coordinateY, map_smul]
  · refine ⟨_, _, chartXWeight_mul_chartYWeight (ferrersWords F) s t i.1 i.2, ?_, ?_⟩
    · simp only [tripleWedgeX, Sum.elim_inr, tripleScale_output, chartScale_coordinateX, map_smul]
    · simp only [tripleWedgeY, Sum.elim_inr, tripleScale_output, chartScale_coordinateY, map_smul]

/-- Pulling back the signed trace pairing by simultaneous `(s,t)` scaling
multiplies its pointwise value by `s*t`, including at collision points. -/
theorem tripleWedgeForm_scale (e : 𝒜 →ₐ[K] K) (v w : PointDerivation e) :
    pointedExactWedgeForm (e.comp (scale).toAlgHom) signs formX formY
      (restrictPointDerivation e (scale).toAlgHom v) (restrictPointDerivation e (scale).toAlgHom w) =
      ((s : K) * (t : K)) * pointedExactWedgeForm e signs formX formY v w := by
  rw [pointedExactWedgeForm, pointedExactWedgeForm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a, b, hWeight, hX, hY⟩ := tripleWedge_coordinates_scale D E F s t i
  have hSign : scale (signs i) = signs i := by
    cases i <;> simp [tripleWedgeSign]
  let : Algebra 𝒜 K := e.toAlgebra
  change e (scale (signs i)) * (v (scale (formX i)) * w (scale (formY i)) -
    w (scale (formX i)) * v (scale (formY i))) = _
  rw [hSign, hX, hY, ← hWeight]
  simp only [Derivation.map_smul, smul_eq_mul]
  ring

end Triple

end QtSelection.Geometry.HamiltonianFlow
