import QtSelection.Geometry.Column.SplittingCurvilinearChartData
import QtSelection.Geometry.Column.SplittingCurvilinearPointCoefficients
import QtSelection.Geometry.Column.SplittingGeneric
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartRingEvaluation

/-!
# The reduced ordered chart on the curvilinear open

The independent variables are the coefficients of `x` as a polynomial in
`y` and the ordered roots of the monic `y` relation.
-/

noncomputable section

open Polynomial
open scoped Polynomial

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n
private abbrev columnLabelsAt (_ : Type u) (n : ℕ) : Type u := OrderedLabel.{u} n

variable (S : Type u) [CommRing S] {n : ℕ} (hn : 0 < n)

local notation "D" => columnIndexAt S n
local notation "Labels" => columnLabelsAt S n
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D

/-- The parameters of the ordered curvilinear chart. -/
abbrev CurvilinearOrderedPolynomialRing (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) S

local notation "P" => CurvilinearOrderedPolynomialRing S n

private abbrev xCoefficients (i : Fin n) : P := MvPolynomial.X (.inl i)
private abbrev orderedRoot (i : Fin n) : P := MvPolynomial.X (.inr i)
private def lowerCoefficients (i : Fin n) : P := (splittingProduct (orderedRoot S)).coeff i.val

/-- The Hilbert projection keeps the horizontal coefficients and replaces the
monic coefficients by the coefficients of the ordered root product. -/
def curvilinearOrderedChartEval : Chart →ₐ[S] P :=
  curvilinearColumnPolynomialPoint (S := S) hn (xCoefficients S) (lowerCoefficients S)

@[instance_reducible]
def curvilinearOrderedChartAlgebra : Algebra Chart P :=
  (curvilinearOrderedChartEval S hn).toRingHom.toAlgebra

theorem curvilinearOrderedChartEval_coefficients :
    curvilinearColumnHomEquiv S hn (curvilinearOrderedChartEval S hn) =
      ((fun i ↦ MvPolynomial.X (.inl i)),
        fun i : Fin n ↦ (splittingProduct (fun j : Fin n ↦
          (MvPolynomial.X (.inr j) : P))).coeff i.val) := by
  apply Prod.ext <;> funext i
  · rw [curvilinearColumnHomEquiv_left]
    exact curvilinearColumnPolynomialPoint_x_first hn (S := S)
      (xCoefficients S) (lowerCoefficients S) i
  · rw [curvilinearColumnHomEquiv_right]
    exact curvilinearColumnPolynomialPoint_neg_y_last hn (S := S)
      (xCoefficients S) (lowerCoefficients S) i

private def orderedEval : OrderedCoordinateRing S n →ₐ[S] P :=
  orderedPointEval S (fun i : Labels ↦
    ((curvilinearPolynomial P (xCoefficients S)).eval (orderedRoot S i.down), orderedRoot S i.down))

variable [IsDomain S]

private theorem orderedEval_compatible :
    (curvilinearOrderedChartEval S hn).toRingHom.comp
        (cycleCoefficientHom S n (ferrersWords D)).toRingHom =
      (orderedEval S (n := n)).toRingHom.comp (orderedCycleCoefficientHom S n).toRingHom := by
  refine curvilinearColumnPolynomialPoint_compatible hn (S := S) (xCoefficients S)
    (lowerCoefficients S) (fun i : Labels ↦ orderedRoot S i.down) ?_ ?_
  · exact MvPolynomial.X_injective.comp (Sum.inr_injective.comp ULift.down_injective)
  · intro i
    rw [show curvilinearMonicPolynomial P (lowerCoefficients S) = splittingProduct (orderedRoot S)
      from curvilinearMonic_coeff_splittingProduct (orderedRoot S)]
    rw [splittingProduct, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i.down)
    simp

private def toParameters : Reduced →+* P :=
  reducedOrderedChartRingLift S D (curvilinearOrderedChartEval S hn).toRingHom
    (orderedEval S).toRingHom (orderedEval_compatible S hn)

private theorem toParameters_input (a : Chart) :
    toParameters S hn (algebraMap Chart Reduced a) = curvilinearOrderedChartEval S hn a := by
  change toParameters S hn (Ideal.Quotient.mk _ (orderedChartInputHom S D a)) = _
  rw [toParameters, reducedOrderedChartRingLift_mk]
  exact DFunLike.congr_fun (orderedChartRingLift_comp_input S D _ _ (orderedEval_compatible S hn)) a

private theorem toParameters_y (i : Labels) :
    toParameters S hn (curvilinearReducedChartCoordinate S i true) = orderedRoot S i.down := by
  change toParameters S hn (Ideal.Quotient.mk _
    (orderedChartPointHom S D (MvPolynomial.X (i, true)))) = _
  rw [toParameters, reducedOrderedChartRingLift_mk]
  have he := DFunLike.congr_fun
    (orderedChartRingLift_comp_points S D _ _ (orderedEval_compatible S hn)) (MvPolynomial.X (i, true))
  exact he.trans (by simp [orderedEval, orderedPointEval])

/-- The reduced isospectral ring of the whole curvilinear chart is the
polynomial ring in horizontal coefficients and ordered vertical roots. -/
def curvilinearReducedChartPolynomialEquiv :
    letI := curvilinearOrderedChartAlgebra S hn
    Reduced ≃ₐ[Chart] P := by
  letI := curvilinearOrderedChartAlgebra S hn
  letI : Algebra S Reduced := Algebra.compHom Reduced (algebraMap S Chart)
  letI : IsScalarTower S Chart Reduced := IsScalarTower.of_algebraMap_eq' (R := S) (S := Chart) (A := Reduced) rfl
  letI : IsScalarTower S Chart P := IsScalarTower.of_algebraMap_eq fun c ↦
    ((curvilinearOrderedChartEval S hn).commutes c).symm
  let forward : Reduced →ₐ[Chart] P :=
    { __ := toParameters S hn
      commutes' := toParameters_input S hn }
  let hA : Chart →ₐ[S] Reduced := IsScalarTower.toAlgHom S Chart Reduced
  let a := curvilinearColumnHorizontalCoefficients S hn
  let b := curvilinearColumnVerticalCoefficients S hn
  let y (i : Fin n) := curvilinearReducedChartCoordinate S (⟨i⟩ : Labels) true
  let back : P →ₐ[S] Reduced := MvPolynomial.aeval (Sum.elim (hA ∘ a) y)
  have hBack_a (i : Fin n) : back (xCoefficients S i) = hA (a i) :=
    MvPolynomial.aeval_X _ _
  have hBack_y (i : Fin n) : back (orderedRoot S i) = y i := MvPolynomial.aeval_X _ _
  have hBack_b (i : Fin n) : back (lowerCoefficients S i) = hA (b i) := by
    have hY : back.toRingHom ∘ orderedRoot S = y := funext hBack_y
    change back.toRingHom ((splittingProduct (orderedRoot S)).coeff i.val) = _
    rw [← Polynomial.coeff_map, splittingProduct_map, hY, curvilinearReducedChart_splittingProduct_eq S hn,
      Polynomial.coeff_map, curvilinearMonicPolynomial_coeff _ i]
    rfl
  have hBackChart : back.comp (curvilinearOrderedChartEval S hn) = hA := by
    let φ := curvilinearColumnHomEquiv S hn (A := Reduced)
    apply φ.injective
    have hLeft := curvilinearColumnHomEquiv_natural S hn (curvilinearOrderedChartEval S hn) back
    have hRight := curvilinearColumnHomEquiv_natural S hn (AlgHom.id S Chart) hA
    rw [AlgHom.comp_id] at hRight
    rw [hLeft, hRight, curvilinearOrderedChartEval_coefficients]
    apply Prod.ext <;> funext i
    · change back (xCoefficients S i) = _
      rw [hBack_a]
      exact congrArg hA (curvilinearColumnHomEquiv_left S hn (AlgHom.id S Chart) i).symm
    · change back (lowerCoefficients S i) = _
      rw [hBack_b]
      exact congrArg hA (curvilinearColumnHomEquiv_right S hn (AlgHom.id S Chart) i).symm
  let backChart : P →ₐ[Chart] Reduced :=
    { __ := back.toRingHom
      commutes' c := DFunLike.congr_fun hBackChart c }
  refine AlgEquiv.ofAlgHom forward backChart ?_ ?_
  · have he : (forward.restrictScalars S).comp back = AlgHom.id S P := by
      apply MvPolynomial.algHom_ext
      rintro (i | i)
      · change toParameters S hn (back (xCoefficients S i)) = xCoefficients S i
        rw [hBack_a]
        change toParameters S hn (algebraMap Chart Reduced (a i)) = _
        rw [toParameters_input]
        exact curvilinearColumnPolynomialPoint_apply_horizontal hn (S := S)
          (xCoefficients S) (lowerCoefficients S) i
      · change toParameters S hn (back (orderedRoot S i)) = orderedRoot S i
        rw [hBack_y]
        exact toParameters_y S hn (⟨i⟩ : Labels)
    exact AlgHom.ext fun c ↦ DFunLike.congr_fun he c
  · apply curvilinearReducedChart_algHom_ext S hn
    intro i
    change back (toParameters S hn (curvilinearReducedChartCoordinate S i true)) = _
    rw [toParameters_y, hBack_y]
    rfl

theorem curvilinearReducedChartPolynomialEquiv_apply_y (i : Labels) :
    letI := curvilinearOrderedChartAlgebra S hn
    curvilinearReducedChartPolynomialEquiv S hn (curvilinearReducedChartCoordinate S i true) =
      (MvPolynomial.X (.inr i.down) : P) :=
  toParameters_y S hn i

end QtSelection.Geometry.Column
