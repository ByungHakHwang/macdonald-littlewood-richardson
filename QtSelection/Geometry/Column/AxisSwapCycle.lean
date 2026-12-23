import QtSelection.Geometry.Column.AxisSwap
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient

/-!
# The characteristic cycle under axis exchange
-/

noncomputable section

open MvPolynomial
open scoped Matrix

namespace QtSelection.Geometry.CycleForm

/-- Exchange the pencil variables for the first and second plane coordinates. -/
def exchangePencil : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro b; cases b <;> rfl

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem form_exchangeAxes (e : ι ≃ κ) (x y : Matrix ι ι R) :
    form (Matrix.reindex e e y) (Matrix.reindex e e x) =
      (form x y).map (MvPolynomial.rename (R := R) exchangePencil).toRingHom := by
  have h : pencil (Matrix.reindex e e y) (Matrix.reindex e e x) =
      Matrix.reindex e e ((pencil x y).map (MvPolynomial.rename (R := R) exchangePencil).toRingHom) := by
    apply Matrix.ext
    intro i j
    simp only [pencil, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, rename_X, rename_C]
    change X false * C (y (e.symm i) (e.symm j)) + X true * C (x (e.symm i) (e.symm j)) =
      X true * C (x (e.symm i) (e.symm j)) + X false * C (y (e.symm i) (e.symm j))
    exact add_comm _ _
  unfold form
  rw [h, Matrix.charpoly_reindex, Matrix.charpoly_map]

end QtSelection.Geometry.CycleForm

namespace QtSelection.Geometry.MonomialChart.Representable

theorem MatrixPoint.exchangeAxes_cycleForm {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {w : ι → ℕ × ℕ} {v : κ → ℕ × ℕ} (P : MatrixPoint R w) (e : ι ≃ κ)
    (h : ∀ i, v (e i) = (w i).swap) :
    (P.exchangeAxes e h).cycleForm =
      P.cycleForm.map (MvPolynomial.rename (R := R) CycleForm.exchangePencil).toRingHom :=
  CycleForm.form_exchangeAxes e P.x P.y

end QtSelection.Geometry.MonomialChart.Representable

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable {n : ℕ}

/-- Swap the exponents of the two variables in a cycle coefficient index. -/
def cycleExchangeAxesIndex (p : CycleIndex.{u} n) : CycleIndex.{u} n :=
  ⟨⟨(p.down.val.1, p.down.val.2.mapDomain CycleForm.exchangePencil), by
    have h := p.down.prop
    change p.down.val.1 + (p.down.val.2.mapDomain CycleForm.exchangePencil) false +
      (p.down.val.2.mapDomain CycleForm.exchangePencil) true = n
    simp only [Finsupp.mapDomain_equiv_apply]
    change p.down.val.1 + p.down.val.2 true + p.down.val.2 false = n
    omega⟩⟩

private theorem exchangePencil_mapDomain_twice (d : Bool →₀ ℕ) :
    (d.mapDomain CycleForm.exchangePencil).mapDomain CycleForm.exchangePencil = d := by
  ext b
  simp only [Finsupp.mapDomain_equiv_apply]
  cases b <;> rfl

@[simp]
theorem cycleExchangeAxesIndex_twice (p : CycleIndex.{u} n) :
    cycleExchangeAxesIndex (cycleExchangeAxesIndex p) = p := by
  apply ULift.ext
  apply Subtype.ext
  exact Prod.ext rfl (exchangePencil_mapDomain_twice _)

/-- Exchanging the two pencil exponents acts on the coefficient ring. -/
def cycleAxisExchange (S : Type u) [CommRing S] (n : ℕ) :
    MvPolynomial (CycleIndex.{u} n) S →ₐ[S] MvPolynomial (CycleIndex.{u} n) S :=
  MvPolynomial.rename cycleExchangeAxesIndex

@[simp]
theorem cycleAxisExchange_comp_self (S : Type u) [CommRing S] (n : ℕ) :
    (cycleAxisExchange S n).comp (cycleAxisExchange S n) = AlgHom.id S _ := by
  apply MvPolynomial.algHom_ext
  intro p
  simp [cycleAxisExchange]

theorem cycleCoefficient_exchangeAxes {R : Type u} [CommRing R] (p : CycleIndex.{u} n)
    (F : Polynomial (MvPolynomial Bool R)) :
    cycleCoefficient p (F.map (MvPolynomial.rename (R := R) CycleForm.exchangePencil).toRingHom) =
      cycleCoefficient (cycleExchangeAxesIndex p) F := by
  let e := CycleForm.exchangePencil
  let d := p.down.val.2
  have hd : (d.mapDomain e).mapDomain e = d := exchangePencil_mapDomain_twice d
  unfold cycleCoefficient
  rw [Polynomial.coeff_map]
  change (MvPolynomial.rename e (F.coeff p.down.val.1)).coeff d =
    (F.coeff p.down.val.1).coeff (d.mapDomain e)
  calc
    _ = (MvPolynomial.rename e (F.coeff p.down.val.1)).coeff ((d.mapDomain e).mapDomain e) :=
      congrArg _ hd.symm
    _ = _ := coeff_rename_mapDomain _ e.injective _ _

variable (S : Type u) [CommRing S]

/-- Exchange the two coordinates of every labelled point. -/
def orderedAxisExchange (n : ℕ) : OrderedCoordinateRing S n →ₐ[S] OrderedCoordinateRing S n :=
  MvPolynomial.rename (fun i : OrderedLabel.{u} n × Bool ↦ (i.1, !i.2))

@[simp]
theorem orderedAxisExchange_X (i : OrderedLabel.{u} n × Bool) :
    orderedAxisExchange S n (X i) = X (i.1, !i.2) :=
  MvPolynomial.rename_X _ _

@[simp]
theorem orderedAxisExchange_comp_self (n : ℕ) :
    (orderedAxisExchange S n).comp (orderedAxisExchange S n) = AlgHom.id S _ := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  cases b <;> simp

private theorem orderedPointForm_exchangeAxes {R : Type u} [CommRing R]
    (p : OrderedLabel.{u} n → R × R) :
    orderedPointForm (fun i ↦ (p i).swap) =
      (orderedPointForm p).map (MvPolynomial.rename (R := R) CycleForm.exchangePencil).toRingHom := by
  rw [orderedPointForm_eq_diagonal, orderedPointForm_eq_diagonal]
  simpa only [Matrix.reindex_refl_refl, Prod.fst_swap, Prod.snd_swap] using CycleForm.form_exchangeAxes
    (Equiv.refl (OrderedLabel.{u} n)) (Matrix.diagonal (fun i ↦ (p i).1))
      (Matrix.diagonal (fun i ↦ (p i).2))

theorem orderedAxisExchange_comp_cycleCoefficientHom :
    (orderedAxisExchange S n).comp (orderedCycleCoefficientHom S n) =
      (orderedCycleCoefficientHom S n).comp (MvPolynomial.rename cycleExchangeAxesIndex) := by
  let p := universalOrderedPoint (n := n) S
  have hp : orderedAxisExchange S n = orderedPointEval S (fun i ↦ (p i).swap) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, b⟩
    cases b <;> simp [orderedPointEval, p, universalOrderedPoint]
  rw [hp, eval_orderedCycleCoefficientHom, orderedPointForm_exchangeAxes]
  apply MvPolynomial.algHom_ext
  intro i
  simp only [aeval_X, AlgHom.comp_apply, rename_X, orderedCycleCoefficientHom]
  exact cycleCoefficient_exchangeAxes _ _

theorem axisExchangeChartHom_comp_cycleCoefficientHom (D E : FerrersIndex.{u} n)
    (e : Equiv.Perm (OrderedLabel.{u} n))
    (h : ∀ i, ferrersWords E (e i) = (ferrersWords D i).swap) :
    (axisExchangeChartHom S e h).comp (cycleCoefficientHom S n (ferrersWords E)) =
      (cycleCoefficientHom S n (ferrersWords D)).comp (MvPolynomial.rename cycleExchangeAxesIndex) := by
  rw [eval_cycleCoefficientHom]
  have hp : pointOfHom (axisExchangeChartHom S e h) =
      (pointOfHom (AlgHom.id S (CoordinateRing S (ferrersWords D)))).exchangeAxes e h := by
    rw [axisExchangeChartHom, pointOfHom_homOfPoint]
  rw [hp, MatrixPoint.exchangeAxes_cycleForm]
  apply MvPolynomial.algHom_ext
  intro i
  simp only [aeval_X, AlgHom.comp_apply, rename_X, cycleCoefficientHom, universalCycleForm]
  exact cycleCoefficient_exchangeAxes _ _

end QtSelection.Geometry.MonomialChart.Atlas

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

universe u

end QtSelection.Geometry.Column
