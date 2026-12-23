import QtSelection.Geometry.CycleForm.Scaling
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient

/-!
# Coordinate scaling and ordered cycle coefficients
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial

universe u

variable {R : Type u} [CommRing R]

/-- The character of the monomial indexing a cycle coefficient. -/
def cycleIndexWeight {n : ℕ} (a b : R) (i : CycleIndex.{u} n) : R :=
  i.down.val.2.prod (fun j k ↦ CycleForm.pencilWeights a b j ^ k)

theorem cycleIndexWeight_map {T : Type u} [CommRing T] {n : ℕ}
    (f : R →+* T) (a b : R) (i : CycleIndex.{u} n) :
    cycleIndexWeight (f a) (f b) i = f (cycleIndexWeight a b i) := by
  unfold cycleIndexWeight Finsupp.prod
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  cases j <;> simp only [CycleForm.pencilWeights_false, CycleForm.pencilWeights_true, map_pow]

theorem cycleCoefficient_form_smul_coordinates
    {ι : Type u} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a b : R) (x y : Matrix ι ι R) (i : CycleIndex.{u} n) :
    cycleCoefficient i (CycleForm.form (a • x) (b • y)) =
      cycleCoefficient i (CycleForm.form x y) * cycleIndexWeight a b i :=
  CycleForm.coeff_form_smul_coordinates a b x y i.down.val.1 i.down.val.2

theorem orderedPointForm_smul_coordinates {n : ℕ} (a b : R) (p : OrderedLabel.{u} n → R × R) :
    orderedPointForm (fun i ↦ (a * (p i).1, b * (p i).2)) =
      (orderedPointForm p).map (CycleForm.scaleVariables (CycleForm.pencilWeights a b)).toRingHom := by
  rw [orderedPointForm_eq_diagonal, orderedPointForm_eq_diagonal, ← CycleForm.form_smul_coordinates]
  simp only [← Matrix.diagonal_smul]
  rfl

theorem cycleCoefficient_orderedPointForm_smul_coordinates {n : ℕ}
    (a b : R) (p : OrderedLabel.{u} n → R × R) (i : CycleIndex.{u} n) :
    cycleCoefficient i (orderedPointForm (fun j ↦ (a * (p j).1, b * (p j).2))) =
      cycleCoefficient i (orderedPointForm p) * cycleIndexWeight a b i := by
  rw [orderedPointForm_smul_coordinates]
  simpa only [cycleCoefficient, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    cycleIndexWeight] using
    CycleForm.coeff_scaleVariables (CycleForm.pencilWeights a b) ((orderedPointForm p).coeff i.down.val.1)
      i.down.val.2

/-- Scaling on the universal cycle coefficient ring. -/
def cycleScale (a b : R) (n : ℕ) : MvPolynomial (CycleIndex.{u} n) R →ₐ[R] MvPolynomial (CycleIndex.{u} n) R :=
  CycleForm.scaleVariables (cycleIndexWeight a b)

@[simp]
theorem cycleScale_X {n : ℕ} (a b : R) (i : CycleIndex.{u} n) :
    cycleScale a b n (X i) = cycleIndexWeight a b i • X i :=
  CycleForm.scaleVariables_X _ _

/-- Simultaneously scale the horizontal and vertical coordinate of each label. -/
def orderedScale (a b : R) (n : ℕ) : OrderedCoordinateRing R n →ₐ[R] OrderedCoordinateRing R n :=
  CycleForm.scaleVariables (fun i ↦ CycleForm.pencilWeights a b i.2)

@[simp]
theorem orderedScale_X {n : ℕ} (a b : R) (i : OrderedLabel.{u} n × Bool) :
    orderedScale a b n (X i) = CycleForm.pencilWeights a b i.2 • X i :=
  CycleForm.scaleVariables_X _ _

private theorem orderedScale_eq_evaluation (a b : R) (n : ℕ) :
    orderedScale a b n = orderedPointEval R (fun i ↦ (a • X (i, false), b • X (i, true))) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  cases j <;> simp [orderedPointEval]

/-- Ordered point coordinates and cycle coefficients carry the same scaling action. -/
theorem orderedScale_comp_cycleCoefficientHom (a b : R) (n : ℕ) :
    (orderedScale a b n).comp (orderedCycleCoefficientHom R n) =
      (orderedCycleCoefficientHom R n).comp (cycleScale a b n) := by
  rw [orderedScale_eq_evaluation, eval_orderedCycleCoefficientHom]
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, aeval_X, cycleScale_X, map_smul]
  have h := cycleCoefficient_orderedPointForm_smul_coordinates
    (algebraMap R (OrderedCoordinateRing R n) a) (algebraMap R (OrderedCoordinateRing R n) b)
    (universalOrderedPoint (n := n) R) i
  simpa only [cycleIndexWeight_map, universalOrderedPoint, Algebra.smul_def, orderedCycleCoefficientHom, aeval_X,
    mul_comm] using h

end QtSelection.Geometry.MonomialChart.Atlas
