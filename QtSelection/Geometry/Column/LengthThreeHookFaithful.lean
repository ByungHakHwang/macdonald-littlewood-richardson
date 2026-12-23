import QtSelection.Geometry.Column.LengthThreeHookChart
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalPencilOpen

/-!
# Scalar faithfulness on the length-three hook

The reduced chart point with coordinates `(0,0)`, `(1,0)`, and `(0,1)`
is separated by the pencil of slope two over every characteristic-zero field.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable
open scoped Matrix

universe u

private abbrev hookIndexAt (_ : Type u) : FerrersIndex.{u} 3 := lengthThreeHookIndex

variable (K : Type u) [Field K]

local notation "D" => hookIndexAt K
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "positiveThree" => (show 0 < 3 by decide)

private def hookReducedParameters : Fin 6 → K := ![1, 0, 0, 0, 0, 1]

private def hookReducedPoints : Fin 3 → K × K := ![(0, 0), (1, 0), (0, 1)]

private def hookReducedChartPoint : Chart →ₐ[K] K :=
  lengthThreeHookChartPoint K (hookReducedParameters K)

private def reducedHookPencilMatrix : Matrix (Fin 3) (Fin 3) (MvPolynomial Bool K) :=
  !![0, 0, 0;
    MvPolynomial.X false, MvPolynomial.X false, 0;
    MvPolynomial.X true, 0, MvPolynomial.X true]

private theorem hookReducedPencil_eq :
    CycleForm.pencil (lengthThreeHookX (hookReducedParameters K))
        (lengthThreeHookY (hookReducedParameters K)) = reducedHookPencilMatrix K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CycleForm.pencil, lengthThreeHookX, lengthThreeHookY, hookReducedParameters, reducedHookPencilMatrix]

private theorem hookReducedPencil_upperTriangular :
    (reducedHookPencilMatrix K)ᵀ.IsUpperTriangular := by
  intro i j hij
  change j.val < i.val at hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp [Matrix.transpose_apply, reducedHookPencilMatrix]

private theorem hookReducedForm_eq :
    CycleForm.form (lengthThreeHookX (hookReducedParameters K))
        (lengthThreeHookY (hookReducedParameters K)) =
      orderedPointForm (hookReducedPoints K ∘ lengthThreeHookOrdering.{u}) := by
  rw [orderedPointForm_eq_diagonal, CycleForm.form_diagonal, CycleForm.form, hookReducedPencil_eq,
    ← Matrix.charpoly_transpose (reducedHookPencilMatrix K),
    Matrix.charpoly_of_isUpperTriangular _ (hookReducedPencil_upperTriangular K)]
  refine Fintype.prod_equiv lengthThreeHookOrdering.{u}.symm _ _ (fun i ↦ ?_)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Matrix.transpose_apply]
  fin_cases i <;> simp [reducedHookPencilMatrix, hookReducedPoints]

private theorem hookReducedChartPoint_cycleForm :
    (pointOfHom (hookReducedChartPoint K)).cycleForm =
      orderedPointForm (hookReducedPoints K ∘ lengthThreeHookOrdering) :=
  (lengthThreeHookChartPoint_cycleForm K (hookReducedParameters K)).trans (hookReducedForm_eq K)

variable [CharZero K]

/-- The evaluation determinant on the ordered hook chart is faithful over the
Hilbert chart ring for any characteristic-zero field, including `QTField`. -/
theorem lengthThreeHookVandermonde_faithful :
    Function.Injective (fun r : Chart ↦ r • reducedOrderedChartVandermonde K D positiveThree) := by
  let : IsDomain Chart := lengthThreeHookChart_isDomain K
  have hinj : Function.Injective (fun i : Fin 3 ↦ CycleForm.pencilValue (2 : K) (hookReducedPoints K i)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [CycleForm.pencilValue, hookReducedPoints] at hij
  have hne : hookReducedChartPoint K (ferrersPencilDiscriminant K D (2 : Chart)) ≠ 0 := by
    apply (eval_ferrersPencilDiscriminant_ne_zero_iff K D (hookReducedChartPoint K) (2 : Chart)
      (hookReducedPoints K ∘ lengthThreeHookOrdering) (hookReducedChartPoint_cycleForm K)).2
    have htwo : hookReducedChartPoint K (2 : Chart) = 2 := map_ofNat _ _
    rw [htwo]
    exact hinj.comp lengthThreeHookOrdering.injective
  have hdisc : ferrersPencilDiscriminant K D (2 : Chart) ≠ 0 := by
    intro h
    apply hne
    rw [h, map_zero]
  exact reducedOrderedChartVandermonde_faithful_of_pencilDiscriminant K D positiveThree (2 : Chart)
    (mem_nonZeroDivisors_of_ne_zero hdisc)

end QtSelection.Geometry.Column
