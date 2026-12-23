import QtSelection.Geometry.CycleForm.PlaneBlocks
import QtSelection.Geometry.MonomialChart.Distraction.Family
import QtSelection.Geometry.Replication.NamedPlane

/-!
# Ordered points in the Newton smoothing

The standard Newton family uses the coordinates `j t` and `i t` for a
cell in row `i` and column `j`. Over each nonzero parameter the ordered
characteristic form is the product of the linear factors of this grid.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Distraction

open Atlas CycleForm MvPolynomial MonomialTangent Replication RowPolynomials
open QuadraticChart (Plane PlaneVar)

universe u

variable (K : Type u) [Field K] (μ : YoungDiagram)

private def gridLabelEquiv (μ : YoungDiagram) : OrderedLabel.{u} μ.card ≃ OrderedCell μ :=
  Equiv.ulift.trans (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_congr (cellOrderEquiv μ).symm]
    exact Fintype.card_ofFinset μ.cells (fun _ ↦ Iff.rfl))).symm

/-- The labelled grid at parameter `t` in the named plane coordinates. -/
def standardSmoothingGridPoints (t : K) (i : OrderedLabel.{u} μ.card) : K × K :=
  let c := ofLex (gridLabelEquiv μ i).val
  ((c.2 : K) * t, (c.1 : K) * t)

variable [CharZero K]

/-- The finite flat Newton family over the polynomial parameter line, in the named plane. -/
def namedStandardSmoothingFamily : AffineFamily PlaneVar (Polynomial K) μ.card :=
  toNamedPlaneFamily (standardSmoothingFamily (k := K) μ)

theorem namedStandardSmoothingFamily_fiber_ideal (t : K) :
    ((namedStandardSmoothingFamily K μ).baseChange (Polynomial.evalRingHom t)).ideal =
      (newtonIdeal μ t (fun j : ℕ ↦ (j : K)) (fun i : ℕ ↦ (i : K))).map
        (namedPlaneEquiv K).toRingHom := by
  rw [namedStandardSmoothingFamily, toNamedPlaneFamily_baseChange, toNamedPlaneFamily_ideal]
  unfold standardSmoothingFamily
  rw [smoothingFamily_fiber_ideal]

/-- At the origin, the smoothing specializes to the prescribed monomial family. -/
@[simp] theorem namedStandardSmoothingFamily_zero :
    (namedStandardSmoothingFamily K μ).baseChange (Polynomial.evalRingHom 0) =
      namedDiagramAffineFamily K μ := by
  apply AffineFamily.ext
  rw [namedStandardSmoothingFamily_fiber_ideal, newtonIdeal_zero, namedDiagramAffineFamily_ideal]

/-- The labels give distinct points at a nonzero parameter. -/
theorem standardSmoothingGridPoints_injective {t : K} (ht : t ≠ 0) :
    Function.Injective (standardSmoothingGridPoints K μ t) := by
  intro i j h
  apply (gridLabelEquiv μ).injective
  apply Subtype.ext
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change ((ofLex (gridLabelEquiv μ i).val).2 : K) * t =
    ((ofLex (gridLabelEquiv μ j).val).2 : K) * t at hx
  change ((ofLex (gridLabelEquiv μ i).val).1 : K) * t =
    ((ofLex (gridLabelEquiv μ j).val).1 : K) * t at hy
  exact Prod.ext (Nat.cast_injective (mul_right_cancel₀ ht hy))
    (Nat.cast_injective (mul_right_cancel₀ ht hx))

private abbrev namedGridFiber (μ : YoungDiagram) (t : K) : AffineFamily PlaneVar K μ.card :=
  (namedStandardSmoothingFamily K μ).baseChange (Polynomial.evalRingHom t)

private def namedGridFiberRename (t : K) :
    (MvPolynomial (Fin 2) K ⧸ newtonIdeal μ t (fun j : ℕ ↦ (j : K)) (fun i : ℕ ↦ (i : K))) ≃ₐ[K]
      (Plane (R := K) ⧸ (namedGridFiber K μ t).ideal) :=
  Ideal.quotientEquivAlg _ _ (namedPlaneEquiv K) (namedStandardSmoothingFamily_fiber_ideal K μ t)

/-- Evaluation identifies a nonzero fibre with the algebra of functions on its labelled grid. -/
def namedStandardSmoothingFiberEquiv {t : K} (ht : t ≠ 0) :
    (Plane (R := K) ⧸ (namedGridFiber K μ t).ideal) ≃ₐ[K] (OrderedLabel.{u} μ.card → K) :=
  (namedGridFiberRename K μ t).symm.trans
    ((quotientGridEquiv μ ht (Nat.cast_injective (R := K)) (Nat.cast_injective (R := K))).trans
      (AlgEquiv.piCongrLeft' K (fun _ : OrderedCell μ ↦ K) (gridLabelEquiv μ).symm))

private theorem namedStandardSmoothingFiberEquiv_mk_rename {t : K} (ht : t ≠ 0)
    (p : MvPolynomial (Fin 2) K) (i : OrderedLabel.{u} μ.card) :
    namedStandardSmoothingFiberEquiv K μ ht
      (Ideal.Quotient.mk (namedGridFiber K μ t).ideal (namedPlaneEquiv K p)) i =
        eval (gridPoint t (fun j : ℕ ↦ (j : K)) (fun j : ℕ ↦ (j : K))
          (ofLex (gridLabelEquiv μ i).val)) p := by
  have hRename : namedGridFiberRename K μ t (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (namedGridFiber K μ t).ideal (namedPlaneEquiv K p) := rfl
  rw [← hRename, namedStandardSmoothingFiberEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    AlgEquiv.trans_apply]
  change quotientGridEquiv μ ht (Nat.cast_injective (R := K)) (Nat.cast_injective (R := K))
    (Ideal.Quotient.mk _ p) ((gridLabelEquiv μ).symm.symm i) = _
  rw [Equiv.symm_symm]
  rfl

private theorem namedStandardSmoothingFiberEquiv_x {t : K} (ht : t ≠ 0) (i : OrderedLabel.{u} μ.card) :
    namedStandardSmoothingFiberEquiv K μ ht (Ideal.Quotient.mk (namedGridFiber K μ t).ideal (X PlaneVar.x)) i =
      (standardSmoothingGridPoints K μ t i).1 := by
  rw [← namedPlaneEquiv_X_zero, namedStandardSmoothingFiberEquiv_mk_rename, eval_X, gridPoint_zero]
  rfl

private theorem namedStandardSmoothingFiberEquiv_y {t : K} (ht : t ≠ 0) (i : OrderedLabel.{u} μ.card) :
    namedStandardSmoothingFiberEquiv K μ ht (Ideal.Quotient.mk (namedGridFiber K μ t).ideal (X PlaneVar.y)) i =
      (standardSmoothingGridPoints K μ t i).2 := by
  rw [← namedPlaneEquiv_X_one, namedStandardSmoothingFiberEquiv_mk_rename, eval_X, gridPoint_one]
  rfl

omit [CharZero K] in
private theorem leftMulMatrix_basisFun {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → K) :
    Algebra.leftMulMatrix (Pi.basisFun K ι) a = Matrix.diagonal a := by
  ext i j
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr]
  change a i * (Pi.basisFun K ι) j i = _
  by_cases h : i = j
  · subst j
    simp [Pi.basisFun_apply]
  · rw [Pi.basisFun_apply, Pi.single_eq_of_ne h, Matrix.diagonal_apply_ne _ h, mul_zero]

/-- At every nonzero parameter the Hilbert cycle is exactly the cycle of the labelled Newton grid. -/
theorem planeFamilyForm_namedStandardSmoothingFamily_fiber {t : K} (ht : t ≠ 0) :
    planeFamilyForm ((namedStandardSmoothingFamily K μ).baseChange (Polynomial.evalRingHom t)) =
      orderedPointForm (standardSmoothingGridPoints K μ t) := by
  let F := namedGridFiber K μ t
  let e := namedStandardSmoothingFiberEquiv K μ ht
  let B := Pi.basisFun K (OrderedLabel.{u} μ.card)
  let x := Ideal.Quotient.mk F.ideal (X PlaneVar.x)
  let y := Ideal.Quotient.mk F.ideal (X PlaneVar.y)
  have hX : e x = fun i ↦ (standardSmoothingGridPoints K μ t i).1 :=
    funext (namedStandardSmoothingFiberEquiv_x K μ ht)
  have hY : e y = fun i ↦ (standardSmoothingGridPoints K μ t i).2 :=
    funext (namedStandardSmoothingFiberEquiv_y K μ ht)
  have he := formOfAlgebra_mapEquiv e.symm B (e x) (e y)
  rw [e.symm_apply_apply, e.symm_apply_apply] at he
  change planeQuotientForm F.ideal = _
  rw [planeQuotientForm_eq_of_basis F.ideal (B.map e.symm.toLinearEquiv)]
  change formOfAlgebra (B.map e.symm.toLinearEquiv) x y = _
  rw [he, hX, hY, orderedPointForm_eq_diagonal, formOfAlgebra]
  change form (Algebra.leftMulMatrix (Pi.basisFun K _) _) (Algebra.leftMulMatrix (Pi.basisFun K _) _) = _
  rw [leftMulMatrix_basisFun, leftMulMatrix_basisFun]

end QtSelection.Geometry.MonomialChart.Distraction
