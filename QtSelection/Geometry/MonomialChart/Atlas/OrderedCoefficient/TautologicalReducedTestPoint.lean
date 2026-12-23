import QtSelection.Geometry.CycleForm.ReducedQuotient
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalPencilOpen
import QtSelection.Geometry.MonomialChart.Distraction.Chart

/-!
# A reduced test point on every Ferrers chart

At parameter one, the Newton grid with integer coordinates is reduced and
has the specified Ferrers basis. Over an algebraically closed characteristic-zero
field a pencil separates its support, so some pencil discriminant is nonzero.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Distraction MvPolynomial QuadraticChart Representable

private def gridPlaneVariables : Fin 2 ≃ PlaneVar where
  toFun i := if i = 0 then .x else .y
  invFun | .x => 0 | .y => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by cases i <;> rfl

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing K (ferrersWords D)
local notation "GridIdeal" => newtonIdeal D.down.val (1 : K) (fun j : ℕ ↦ (j : K)) (fun i : ℕ ↦ (i : K))

/-- The Newton grid ideal in the plane coordinates of the Ferrers chart. -/
def ferrersReducedTestIdeal : Ideal (Plane (R := K)) :=
  Ideal.map (renameEquiv K gridPlaneVariables).toRingEquiv.toRingHom GridIdeal

private def gridRenameQuotient : (MvPolynomial (Fin 2) K ⧸ GridIdeal) ≃ₐ[K]
    (Plane (R := K) ⧸ ferrersReducedTestIdeal K D) :=
  Ideal.quotientEquivAlg _ _ (renameEquiv K gridPlaneVariables) rfl

variable [CharZero K]

private theorem ferrersReducedTestIdeal_basis :
    HasMonomialBasis (ferrersWords D) (ferrersReducedTestIdeal K D) := by
  apply hasMonomialBasis_ferrersWords D
  let B : Module.Basis (OrderedCell D.down.val) K (MvPolynomial (Fin 2) K ⧸ GridIdeal) :=
    quotientMonomialBasis D.down.val one_ne_zero (Nat.cast_injective (R := K)) (Nat.cast_injective (R := K))
  let e := gridRenameQuotient K D
  refine ⟨(B.map e.toLinearEquiv).reindex (cellOrderEquiv D.down.val).symm, ?_⟩
  intro c
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply]
  change e (B (cellOrderEquiv D.down.val c)) = _
  rw [show B (cellOrderEquiv D.down.val c) =
      Ideal.Quotient.mk GridIdeal (monomial (MonomialTangent.cellExponent c.val) 1) from
    quotientMonomialBasis_apply D.down.val one_ne_zero (Nat.cast_injective (R := K))
      (Nat.cast_injective (R := K)) (cellOrderEquiv D.down.val c)]
  change Ideal.Quotient.mk (ferrersReducedTestIdeal K D)
    ((renameEquiv K gridPlaneVariables) (monomial (MonomialTangent.cellExponent c.val) 1)) = _
  congr 1
  have hmonomial : monomial (MonomialTangent.cellExponent c.val) (1 : K) =
      X (0 : Fin 2) ^ c.val.2 * X (1 : Fin 2) ^ c.val.1 := by
    simp only [X_pow_eq_monomial, MonomialTangent.cellExponent, monomial_mul_monomial, mul_one]
  rw [hmonomial, map_mul, map_pow, map_pow]
  change rename gridPlaneVariables (X (0 : Fin 2)) ^ c.val.2 *
    rename gridPlaneVariables (X (1 : Fin 2)) ^ c.val.1 = _
  rw [rename_X, rename_X]
  rfl

/-- The field-valued Ferrers chart point whose coordinates describe the reduced Newton grid. -/
def ferrersReducedTestPoint : ChartRing →ₐ[K] K :=
  homEquivChartIdeal.symm ⟨ferrersReducedTestIdeal K D, ferrersReducedTestIdeal_basis K D⟩

@[simp]
theorem ferrersReducedTestPoint_ideal :
    (pointOfHom (ferrersReducedTestPoint K D)).toOperators.ideal = ferrersReducedTestIdeal K D := by
  change (homEquivChartIdeal (ferrersReducedTestPoint K D)).val = _
  rw [ferrersReducedTestPoint, homEquivChartIdeal.apply_symm_apply]

/-- The tautological algebra of the test point is the product of one field for each grid cell. -/
def ferrersReducedTestPoint_quotientEquiv :
    (Plane (R := K) ⧸ (pointOfHom (ferrersReducedTestPoint K D)).toOperators.ideal) ≃ₐ[K]
      (OrderedCell D.down.val → K) :=
  (Ideal.quotientEquivAlgOfEq K (ferrersReducedTestPoint_ideal K D)).trans
    ((gridRenameQuotient K D).symm.trans
      (quotientGridEquiv D.down.val one_ne_zero (Nat.cast_injective (R := K)) (Nat.cast_injective (R := K))))

/-- The Ferrers chart test point has reduced tautological algebra. -/
theorem ferrersReducedTestPoint_isReduced :
    IsReduced (Plane (R := K) ⧸ (pointOfHom (ferrersReducedTestPoint K D)).toOperators.ideal) :=
  isReduced_of_injective (ferrersReducedTestPoint_quotientEquiv K D)
    (ferrersReducedTestPoint_quotientEquiv K D).injective

private theorem exists_injective_pencil_of_injective_points {F ι : Type*} [Field F] [Infinite F]
    [Fintype ι] (p : ι → F × F) (hp : Function.Injective p) :
    ∃ t : F, Function.Injective (fun i ↦ CycleForm.pencilValue t (p i)) := by
  classical
  let bad (ij : ι × ι) := ((p ij.2).1 - (p ij.1).1) / ((p ij.1).2 - (p ij.2).2)
  obtain ⟨s, _, hs⟩ := Set.infinite_univ.exists_notMem_finset (Finset.univ.image bad)
  refine ⟨s, fun i j h ↦ hp ?_⟩
  by_cases hy : (p i).2 = (p j).2
  · exact Prod.ext (add_right_cancel (by simpa only [CycleForm.pencilValue, hy] using h)) hy
  · have hbad : s = bad (i, j) := by
      apply (eq_div_iff (sub_ne_zero.mpr hy)).mpr
      unfold CycleForm.pencilValue at h
      dsimp [bad]
      linear_combination h
    exact (hs (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, hbad.symm⟩)).elim

variable [IsAlgClosed K]

/-- In each Ferrers chart over an algebraically closed characteristic-zero field,
a pencil discriminant is nonzero. -/
theorem exists_ferrersPencilDiscriminant_ne_zero :
    ∃ s : K, ferrersPencilDiscriminant K D (algebraMap K ChartRing s) ≠ 0 := by
  let f := ferrersReducedTestPoint K D
  let P := pointOfHom f
  let : IsReduced (Plane (R := K) ⧸ P.toOperators.ideal) := ferrersReducedTestPoint_isReduced K D
  obtain ⟨c, hcard, hc⟩ := CycleForm.exists_cycle_of_commute P.x P.y P.commute
  change P.cycleForm = CycleForm.cyclePolynomial c at hc
  have hnodup := CycleForm.nodup_of_formOfAlgebra_planeQuotient_eq_cyclePolynomial
    P.toOperators.ideal P.toOperators.quotientBasis (P.cycleForm_eq_quotient.symm.trans hc)
  obtain ⟨p, hp⟩ := exists_orderedCycle_eq c (show c.card = n by simpa using hcard)
  have hinj := Fintype.nodup_map_univ_iff_injective.mp
    (show (orderedCycle p).Nodup from hp.symm ▸ hnodup)
  obtain ⟨s, hs⟩ := exists_injective_pencil_of_injective_points p hinj
  have hcycle : P.cycleForm = orderedPointForm p := by
    rw [orderedPointForm, hp]
    exact hc
  have heval : f (algebraMap K ChartRing s) = s := by
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have hne := (eval_ferrersPencilDiscriminant_ne_zero_iff K D f
    (algebraMap K ChartRing s) p hcycle).mpr (by simpa only [heval] using hs)
  exact ⟨s, fun h ↦ hne (by rw [h, map_zero])⟩

/-- A domain Ferrers chart over an algebraically closed characteristic-zero field
has a faithful ordered evaluation determinant. -/
theorem reducedOrderedChartVandermonde_faithful_of_domain_grid [IsDomain ChartRing] (hn : 0 < n) :
    Function.Injective (fun r : ChartRing ↦ r • reducedOrderedChartVandermonde K D hn) := by
  obtain ⟨s, hs⟩ := exists_ferrersPencilDiscriminant_ne_zero K D
  exact reducedOrderedChartVandermonde_faithful_of_pencilDiscriminant K D hn
    (algebraMap K ChartRing s) (mem_nonZeroDivisors_of_ne_zero hs)

end QtSelection.Geometry.MonomialChart.Atlas
