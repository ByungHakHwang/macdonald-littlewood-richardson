import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiber

/-!
# Cycle identities in the actual isospectral fibre algebra
-/

open scoped TensorProduct

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)
variable (R : Type u) [CommRing R] [Algebra (CoordinateRing S (ferrersWords D)) R]

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "ReducedRing" => reducedOrderedChartRing S D
local notation "FiberRing" => orderedChartFiberRing S D R
local notation "includeReduced" =>
  (Algebra.TensorProduct.includeRight (R := ChartRing) : ReducedRing →ₐ[ChartRing] FiberRing)

private def chartFiberOrderedHom : OrderedCoordinateRing S n →+* FiberRing :=
  (includeReduced).toRingHom.comp ((Ideal.Quotient.mk _).comp (orderedChartPointHom S D))

private theorem chartFiberCoefficient_relation (a : MvPolynomial (CycleIndex.{u} n) S) :
    chartFiberOrderedHom S D R (orderedCycleCoefficientHom S n a) =
      algebraMap R FiberRing (algebraMap ChartRing R (cycleCoefficientHom S n (ferrersWords D) a)) := by
  change includeReduced (Ideal.Quotient.mk _ (orderedChartPointHom S D
    (orderedCycleCoefficientHom S n a))) = _
  rw [← orderedChartCoefficient_relation]
  exact (Algebra.TensorProduct.algebraMap_apply' (cycleCoefficientHom S n (ferrersWords D) a)).symm

variable [Algebra S R] [IsScalarTower S (CoordinateRing S (ferrersWords D)) R]

/-- The ordered labels of the base-changed ring have the cycle of its Hilbert point,
including all coefficient equations over a possibly nonreduced base. -/
theorem orderedChartFiber_cycleForm :
    orderedPointForm (fun i ↦ (orderedChartFiberCoordinate S D R (i, false),
      orderedChartFiberCoordinate S D R (i, true))) =
      (pointOfHom (IsScalarTower.toAlgHom S ChartRing R)).cycleForm.map
        (MvPolynomial.map (algebraMap R FiberRing)) := by
  let f := IsScalarTower.toAlgHom S ChartRing R
  let P := pointOfHom f
  have hMap : orderedPointForm (fun i ↦ (orderedChartFiberCoordinate S D R (i, false),
      orderedChartFiberCoordinate S D R (i, true))) =
      (orderedPointForm (universalOrderedPoint S)).map (MvPolynomial.map (chartFiberOrderedHom S D R)) :=
    (orderedPointForm_map (chartFiberOrderedHom S D R) (universalOrderedPoint (n := n) S)).symm
  have h (i : CycleIndex.{u} n) :
      chartFiberOrderedHom S D R (cycleCoefficient i (orderedPointForm (universalOrderedPoint S))) =
        algebraMap R FiberRing (cycleCoefficient i P.cycleForm) := by
    have hHilbert := DFunLike.congr_fun (eval_cycleCoefficientHom S n (ferrersWords D) f) (X i)
    simp only [AlgHom.comp_apply, aeval_X] at hHilbert
    rw [← hHilbert]
    change _ = algebraMap R FiberRing
      (algebraMap ChartRing R (cycleCoefficientHom S n (ferrersWords D) (X i)))
    simpa only [orderedCycleCoefficientHom, aeval_X] using
      chartFiberCoefficient_relation S D R (X i)
  refine hMap.trans ?_
  rw [orderedPointForm_eq_diagonal]
  change (CycleForm.form _ _).map _ = (CycleForm.form P.x P.y).map _
  rw [← CycleForm.form_map, ← CycleForm.form_map]
  apply CycleForm.form_ext rfl
  intro k d hd
  let i : CycleIndex.{u} n := ⟨⟨(k, d), by simpa using hd⟩⟩
  simpa only [CycleForm.form_map, cycleCoefficient, Polynomial.coeff_map, MvPolynomial.coeff_map,
    orderedPointForm_eq_diagonal, MatrixPoint.cycleForm, i] using h i

private theorem projectY_form {ι T : Type u} [CommRing T] [Fintype ι] [DecidableEq ι]
    (x y : Matrix ι ι T) :
    (CycleForm.form x y).map (eval (fun b : Bool ↦ if b then (1 : T) else 0)) = y.charpoly := by
  rw [CycleForm.form, ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp [CycleForm.pencil]

/-- The product of the linear factors of the ordered vertical coordinates is the
characteristic polynomial of multiplication by `y` on the Hilbert quotient. -/
theorem orderedChartFiber_yPolynomial :
    (∏ i : OrderedLabel.{u} n, (Polynomial.X -
      Polynomial.C (orderedChartFiberCoordinate S D R (i, true)))) =
      ((pointOfHom (IsScalarTower.toAlgHom S ChartRing R)).y.charpoly).map (algebraMap R FiberRing) := by
  let P := pointOfHom (IsScalarTower.toAlgHom S ChartRing R)
  have h := congrArg (fun F : Polynomial (MvPolynomial Bool FiberRing) ↦
    F.map (eval (fun b : Bool ↦ if b then (1 : FiberRing) else 0)))
    (orderedChartFiber_cycleForm S D R)
  rw [orderedPointForm_eq_diagonal, projectY_form, Matrix.charpoly_diagonal] at h
  have hr : P.cycleForm.map (MvPolynomial.map (algebraMap R FiberRing)) =
      CycleForm.form (P.x.map (algebraMap R FiberRing)) (P.y.map (algebraMap R FiberRing)) :=
    (CycleForm.form_map _ _ _).symm
  rw [show (pointOfHom (IsScalarTower.toAlgHom S ChartRing R)).cycleForm = P.cycleForm from rfl,
    hr, projectY_form, Matrix.charpoly_map] at h
  exact h

end QtSelection.Geometry.MonomialChart.Atlas
