import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberAlternation
import QtSelection.Geometry.RowPolynomial.BialternantExtraction

/-!
# Schur alternation in an actual ordered chart

Permutations supported on selected labels act on the scalar-extended
isospectral algebra. The alternating functional therefore changes
the selected staircase exponents to beta numbers, with all other labels fixed.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial

universe u

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)
variable (R : Type u) [CommRing R] [Algebra ℚ R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing K D
local notation "Fiber" => orderedChartFiberRing K D R

variable {s t : ℕ} (e : Fin s ⊕ Fin t ≃ OrderedLabel.{u} n)

private def permSelected (g : Equiv.Perm (Fin s)) : Equiv.Perm (OrderedLabel.{u} n) :=
  e.permCongr (Equiv.sumCongr g (Equiv.refl (Fin t)))

private theorem permSelected_inl (g : Equiv.Perm (Fin s)) (i : Fin s) :
    permSelected e g (e (Sum.inl i)) = e (Sum.inl (g i)) := by
  simp [permSelected, Equiv.permCongr_apply]

private theorem permSelected_inr (g : Equiv.Perm (Fin s)) (i : Fin t) :
    permSelected e g (e (Sum.inr i)) = e (Sum.inr i) := by
  simp [permSelected, Equiv.permCongr_apply]

private theorem sign_permSelected (g : Equiv.Perm (Fin s)) :
    Equiv.Perm.sign (permSelected e g) = Equiv.Perm.sign g := by
  simp [permSelected, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private def fiberAlternate (a : Module.Dual Chart Reduced) : Module.Dual R Fiber :=
  @Module.Dual.baseChange Chart _ Reduced _ _ R _ _ a

local notation:max "xx" i:max => orderedChartFiberCoordinate K D R (i, false)
local notation:max "yy" i:max => orderedChartFiberCoordinate K D R (i, true)

private def selectedFactor (inv : OrderedLabel.{u} n → Fiber)
    (q : MvPolynomial (Fin t × Bool) R) : Fiber :=
  (∏ i : Fin s, inv (e (Sum.inl i))) *
    aeval (fun i : Fin t × Bool ↦ orderedChartFiberCoordinate K D R (e (Sum.inr i.1), i.2)) q

private def selectedSchur (shape : YoungDiagram) : Fiber :=
  aeval (fun i : Fin s ↦ yy (e (Sum.inl i))) (TauCeti.diagramSchurPoly s R shape)

private def selectedPowers (powers : Fin s → ℕ) : Fiber :=
  ∏ i, yy (e (Sum.inl i)) ^ powers i

/-- The alternating chart functional changes the staircase powers at the
selected labels to the beta numbers of the Schur shape. All polynomials
in the unselected coordinates may be included in the remaining factor. -/
theorem orderedChartFiberAlternate_schur_times_staircase
    (a : Module.Dual Chart Reduced)
    (_ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap =
      orderedChartAlternate K D)
    (u₀ : R) (inv : OrderedLabel.{u} n → Fiber)
    (_hInv : ∀ i, inv i * (algebraMap R Fiber u₀ - xx i) = 1)
    (q : MvPolynomial (Fin t × Bool) R)
    (shape : YoungDiagram) (_hShape : shape.colLen 0 ≤ s) :
    fiberAlternate K D R a ((selectedFactor K D R e inv q * selectedSchur K D R e shape) *
      selectedPowers K D R e (fun i ↦ s - 1 - i.val)) =
      fiberAlternate K D R a (selectedFactor K D R e inv q * selectedPowers K D R e (fun i ↦ shape.betaNumber s i)) := by
  let act (g : Equiv.Perm (Fin s)) :=
    orderedChartFiberRelabelEquiv K D R hn (permSelected e g)
  have hAct (g : Equiv.Perm (Fin s)) (z : Fiber) :
      act g z = orderedChartFiberRelabel K D R (permSelected e g) z := rfl
  have hAlt (g : Equiv.Perm (Fin s)) (z : Fiber) :
      fiberAlternate K D R a (act g z) = (Equiv.Perm.sign g : ℤ) • fiberAlternate K D R a z := by
    exact (orderedChartFiberAlternate_relabel K D hn R a _ha (permSelected e g) z).trans
      (congrArg (fun σ : ℤˣ ↦ (σ : ℤ) • fiberAlternate K D R a z) (sign_permSelected e g))
  have hY (g : Equiv.Perm (Fin s)) (i : Fin s) :
      act g (yy (e (Sum.inl i))) = yy (e (Sum.inl (g i))) := by
    rw [hAct, orderedChartFiberRelabel_coordinate, permSelected_inl]
  have hInvAct (g : Equiv.Perm (Fin s)) (i : Fin s) :
      act g (inv (e (Sum.inl i))) = inv (e (Sum.inl (g i))) := by
    have hh := congrArg (act g) (_hInv (e (Sum.inl i)))
    rw [map_mul, map_sub, (act g).commutes, map_one] at hh
    have hX : act g (xx (e (Sum.inl i))) = xx (e (Sum.inl (g i))) := by
      rw [hAct, orderedChartFiberRelabel_coordinate, permSelected_inl]
    rw [hX] at hh
    calc
      _ = act g (inv (e (Sum.inl i))) *
          ((algebraMap R Fiber u₀ - xx (e (Sum.inl (g i)))) * inv (e (Sum.inl (g i)))) := by
          rw [mul_comm (algebraMap R Fiber u₀ - _) _, _hInv, mul_one]
      _ = inv (e (Sum.inl (g i))) := by rw [← mul_assoc, hh, one_mul]
  let coord (i : Fin t × Bool) := orderedChartFiberCoordinate K D R (e (Sum.inr i.1), i.2)
  have hQ (g : Equiv.Perm (Fin s)) : act g (aeval coord q) = aeval coord q := by
    have he : (act g).toAlgHom.comp (aeval coord) = aeval coord := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X]
      change act g (coord i) = coord i
      rw [hAct]
      simp [coord, permSelected_inr]
    exact DFunLike.congr_fun he q
  unfold selectedSchur selectedPowers
  refine RowPolynomial.apply_alternating_schur_times_staircase act (fiberAlternate K D R a) hAlt _ hY _ ?_ shape _hShape
  intro g
  rw [selectedFactor, map_mul, map_prod, hQ]
  simp only [hInvAct]
  congr 1
  exact Fintype.prod_equiv g _ _ (fun _ ↦ rfl)

end QtSelection.Geometry.MonomialChart.Atlas
