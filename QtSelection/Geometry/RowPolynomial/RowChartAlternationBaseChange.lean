import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiber
import QtSelection.Geometry.RowPolynomial.GraphDivisibilityExtraction

/-!
# Base change of a chart functional with fixed factors

A chart determinant functional can absorb the fixed factors before
scalar extension. The canonical tensor cancellation carries this
functional, the selected coordinates and their Schur values to the
extended ordered chart.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct Polynomial

namespace QtSelection.Geometry.RowPolynomial

variable {C R S A : Type*} [CommRing C] [CommRing R] [CommRing S] [CommRing A]
    [Algebra C R] [Algebra C S] [Algebra R S] [IsScalarTower C R S] [Algebra C A]

/-- Absorbing a fixed multiplier into the functional commutes with extending
scalars and identifying the two successive extensions with the direct one. -/
theorem dual_baseChange_comp_mul_cancelBaseChange
    (a : A →ₗ[C] C) (q : R ⊗[C] A) (z : S ⊗[R] (R ⊗[C] A)) :
    Module.Dual.baseChange S ((Module.Dual.baseChange R a).comp
      (LinearMap.mul R (R ⊗[C] A) q)) z =
    Module.Dual.baseChange S a
      (Algebra.TensorProduct.cancelBaseChange C R S S A ((1 : S) ⊗ₜ[R] q) *
        Algebra.TensorProduct.cancelBaseChange C R S S A z) := by
  let E := Algebra.TensorProduct.cancelBaseChange C R S S A
  have h (x : S ⊗[R] (R ⊗[C] A)) :
      Module.Dual.baseChange S (Module.Dual.baseChange R a) x =
        Module.Dual.baseChange S a (E x) := by
    rw [Module.Dual.baseChange_baseChange]
    rfl
  change _ = Module.Dual.baseChange S a (E ((1 : S) ⊗ₜ[R] q) * E z)
  rw [← map_mul, ← h]
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp only [Module.Dual.baseChange_apply_tmul, LinearMap.comp_apply, LinearMap.mul_apply']
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

end QtSelection.Geometry.RowPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable RowPolynomial

universe u

variable (K : Type u) [CommRing K] {n : ℕ} (D : FerrersIndex.{u} n)
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
    [Algebra (CoordinateRing K (ferrersWords D)) S]
    [IsScalarTower (CoordinateRing K (ferrersWords D)) R S]

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Ordered" => reducedOrderedChartRing K D
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K D S
local notation "E" => Algebra.TensorProduct.cancelBaseChange Chart R S S Ordered

/-- Each ordered coordinate retains its label when two scalar extensions
are identified with one. -/
@[simp] theorem orderedChartFiberCoordinate_cancelBaseChange_tmul
    (s : S) (v : OrderedLabel.{u} n × Bool) :
    E (s ⊗ₜ[R] orderedChartFiberCoordinate K D R v) =
      s • orderedChartFiberCoordinate K D S v := by
  let p : Ordered := Ideal.Quotient.mk _ (orderedChartPointHom K D (X v))
  change E (s ⊗ₜ[R] ((1 : R) ⊗ₜ[Chart] p)) = s • ((1 : S) ⊗ₜ[Chart] p)
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

/-- Schur evaluation on selected labels is compatible with the same
identification of scalar extensions. -/
theorem orderedChartFiberSchur_cancelBaseChange {m : ℕ} (y : Fin m → OrderedLabel.{u} n)
    (shape : YoungDiagram) :
    E (rowSchurValue S
      (fun i ↦ (1 : S) ⊗ₜ[R] orderedChartFiberCoordinate K D R (y i, true)) shape) =
        rowSchurValue S (fun i ↦ orderedChartFiberCoordinate K D S (y i, true)) shape := by
  unfold rowSchurValue
  calc
    _ = aeval (fun i ↦ E ((1 : S) ⊗ₜ[R] orderedChartFiberCoordinate K D R (y i, true)))
        (TauCeti.diagramSchurPoly m S shape) :=
      MvPolynomial.comp_aeval_apply _ (E).toAlgHom _
    _ = _ := by simp

/-- The selected horizontal factors become the actual labelled factors
in the ordered chart over the localized coefficient algebra. -/
theorem orderedChartFiberLocalizedDenominator_cancelBaseChange [Algebra R[X] S]
    {m : ℕ} (x : Fin m → OrderedLabel.{u} n) :
    E (rowLocalizedDenominator R A S
      (fun i ↦ orderedChartFiberCoordinate K D R (x i, false))) =
    ∏ i, (algebraMap S B (algebraMap R[X] S Polynomial.X) -
      orderedChartFiberCoordinate K D S (x i, false)) := by
  unfold rowLocalizedDenominator
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_sub, orderedChartFiberCoordinate_cancelBaseChange_tmul, one_smul]
  exact congrArg (fun p : B ↦ p - orderedChartFiberCoordinate K D S (x i, false))
    ((E).commutes _)

/-- A product inverse in the extended ordered chart gives a product inverse
in the successive tensor extension used by coefficient extraction. -/
theorem orderedChartFiberLocalizedDenominator_inv_cancelBaseChange [Algebra R[X] S]
    {m : ℕ} (x : Fin m → OrderedLabel.{u} n) (w : B)
    (h : w * ∏ i, (algebraMap S B (algebraMap R[X] S Polynomial.X) -
      orderedChartFiberCoordinate K D S (x i, false)) = 1) :
    (E).symm w * rowLocalizedDenominator R A S
      (fun i ↦ orderedChartFiberCoordinate K D R (x i, false)) = 1 := by
  apply (E).injective
  simpa only [map_mul, map_one, AlgEquiv.apply_symm_apply,
    orderedChartFiberLocalizedDenominator_cancelBaseChange] using h

/-- Evaluate the functional with its fixed multiplier on the localized Schur
term, using the direct ordered chart over the extended coefficients. -/
theorem orderedChartFiberAlternate_baseChange_comp_mul_schur
    (a : Ordered →ₗ[Chart] Chart) (q : A) (w : B) {m : ℕ}
    (y : Fin m → OrderedLabel.{u} n) (shape : YoungDiagram) :
    Module.Dual.baseChange S ((Module.Dual.baseChange R a).comp (LinearMap.mul R A q))
      ((E).symm w * rowSchurValue S
        (fun i ↦ (1 : S) ⊗ₜ[R] orderedChartFiberCoordinate K D R (y i, true)) shape) =
      Module.Dual.baseChange S a ((E ((1 : S) ⊗ₜ[R] q) * w) *
        rowSchurValue S (fun i ↦ orderedChartFiberCoordinate K D S (y i, true)) shape) := by
  rw [dual_baseChange_comp_mul_cancelBaseChange, map_mul (E), AlgEquiv.apply_symm_apply,
    orderedChartFiberSchur_cancelBaseChange, mul_assoc]

end QtSelection.Geometry.MonomialChart.Atlas
