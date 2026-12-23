import QtSelection.Geometry.Column.CurvilinearChart
import QtSelection.Geometry.Column.SplittingAlgebra
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCycle

/-!
# The equations of the ordered curvilinear chart

The labelled tautological equations express every horizontal coordinate in
terms of its vertical coordinate. The vertical characteristic polynomial
records the entire ordered list of vertical coordinates.
-/

noncomputable section

open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable
open QuadraticChart (Plane PlaneVar)

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (hn : 0 < n)

private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n

private abbrev columnLabelsAt (_ : Type u) (n : ℕ) : Type u := OrderedLabel.{u} n

local notation "D" => columnIndexAt S n
local notation "E" => (curvilinearColumnOrdering n : columnLabelsAt S n ≃ Fin n)
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "P" => pointOfHom (AlgHom.id S Chart)

/-- The horizontal polynomial is read from the first column of multiplication by `x`. -/
def curvilinearColumnHorizontalCoefficients (i : Fin n) : Chart :=
  (P).x ((E).symm i) ((E).symm (curvilinearFirst hn))

/-- The monic vertical relation is read from the last column of multiplication by `y`. -/
def curvilinearColumnVerticalCoefficients (i : Fin n) : Chart :=
  -(P).y ((E).symm i) ((E).symm (curvilinearLast hn))

/-- The coordinate of an ordered label on the reduced column chart. -/
def curvilinearReducedChartCoordinate (i : OrderedLabel.{u} n) (b : Bool) : Reduced :=
  Ideal.Quotient.mk _ (orderedChartPointHom S D (MvPolynomial.X (i, b)))

private def universalCurvilinearOperators :
    Operators (Pi.basisFun Chart (OrderedLabel.{u} n)) (curvilinearWords E) where
  x := (P).toOperators.x
  y := (P).toOperators.y
  vector := (P).toOperators.vector
  commute := (P).toOperators.commute
  word_eq i := by
    rw [← ferrersWords_curvilinearColumn n]
    exact (P).toOperators.word_eq i

private theorem universalCurvilinearOperators_horizontal :
    (curvilinearOperatorCoefficients Chart E hn (universalCurvilinearOperators S (n := n))).1 =
      curvilinearColumnHorizontalCoefficients S hn := by
  funext i
  change (curvilinearBasis Chart E).equivFun
    ((P).toOperators.x (curvilinearBasis Chart E (curvilinearFirst hn))) i = _
  simp only [curvilinearBasis_coords, curvilinearBasis_apply, Pi.basisFun_apply,
    MatrixPoint.toOperators, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  rfl

private theorem universalCurvilinearOperators_vertical :
    (curvilinearOperatorCoefficients Chart E hn (universalCurvilinearOperators S (n := n))).2 =
      curvilinearColumnVerticalCoefficients S hn := by
  funext i
  change (-(curvilinearBasis Chart E).equivFun
    ((P).toOperators.y (curvilinearBasis Chart E (curvilinearLast hn)))) i = _
  simp only [Pi.neg_apply, curvilinearBasis_coords, curvilinearBasis_apply, Pi.basisFun_apply,
    MatrixPoint.toOperators, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  rfl

private theorem horizontal_relation_mem :
    MvPolynomial.X PlaneVar.x - ∑ j : Fin n,
      MvPolynomial.C (curvilinearColumnHorizontalCoefficients S hn j) *
        MvPolynomial.X PlaneVar.y ^ j.val ∈ orderedChartTautologicalIdeal S D := by
  let Op := (P).toOperators
  change Op.evaluate _ = 0
  rw [map_sub, Operators.evaluate_x, map_sum, sub_eq_zero]
  have hConst (a : Chart) : Op.evaluate (MvPolynomial.C a) = algebraMap Chart _ a :=
    Op.evaluate.commutes a
  simp only [map_mul, map_pow, Operators.evaluate_y, hConst, ← Algebra.smul_def]
  change Op.x = curvilinearPolynomialOperator Chart (curvilinearColumnHorizontalCoefficients S hn) Op.y
  have hx := curvilinearOperators_x_eq_polynomial Chart E hn (universalCurvilinearOperators S (n := n))
  rwa [universalCurvilinearOperators_horizontal] at hx

/-- Each horizontal coordinate is obtained by evaluating the chart polynomial at its own vertical label. -/
theorem curvilinearReducedChart_x_eq_eval (i : OrderedLabel.{u} n) :
    curvilinearReducedChartCoordinate S i false =
      ((curvilinearPolynomial Chart (curvilinearColumnHorizontalCoefficients S hn)).map
        (algebraMap Chart Reduced)).eval (curvilinearReducedChartCoordinate S i true) := by
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr
    (orderedChartLabelEval_mem_nilradical S D hn i (horizontal_relation_mem S hn))
  simp only [orderedChartLabelEval, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C] at hz
  change curvilinearReducedChartCoordinate S i false - ∑ j : Fin n,
    algebraMap Chart Reduced (curvilinearColumnHorizontalCoefficients S hn j) *
      curvilinearReducedChartCoordinate S i true ^ j.val = 0 at hz
  simpa only [curvilinearPolynomial, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using sub_eq_zero.mp hz

private theorem universal_vertical_charpoly :
    (P).y.charpoly = curvilinearMonicPolynomial Chart (curvilinearColumnVerticalCoefficients S hn) := by
  have hy := curvilinearOperators_y_eq_companion Chart E hn (universalCurvilinearOperators S (n := n))
  rw [universalCurvilinearOperators_vertical] at hy
  have hm : LinearMap.toMatrixAlgEquiv' (universalCurvilinearOperators S (n := n)).y = (P).y :=
    LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _
  rw [← hm, hy]
  change (LinearMap.toMatrix (Pi.basisFun Chart (OrderedLabel.{u} n))
    (Pi.basisFun Chart (OrderedLabel.{u} n))
    (curvilinearCompanion Chart E (curvilinearColumnVerticalCoefficients S hn))).charpoly = _
  rw [LinearMap.charpoly_toMatrix, curvilinearCompanion_charpoly Chart E hn]

/-- The ordered vertical coordinates split the universal monic vertical relation. -/
theorem curvilinearReducedChart_splittingProduct_eq :
    splittingProduct (fun j : Fin n ↦ curvilinearReducedChartCoordinate S (⟨j⟩ : OrderedLabel.{u} n) true) =
      (curvilinearMonicPolynomial Chart (curvilinearColumnVerticalCoefficients S hn)).map
        (algebraMap Chart Reduced) := by
  let lid := Algebra.TensorProduct.lid Chart Reduced
  have hId : IsScalarTower.toAlgHom S Chart Chart = AlgHom.id S Chart := by
    ext a
    simp
  have h := orderedChartFiber_yPolynomial S D Chart
  rw [hId, universal_vertical_charpoly S hn] at h
  have hCoord (i : OrderedLabel.{u} n) :
      lid.toRingHom (orderedChartFiberCoordinate S D Chart (i, true)) =
        curvilinearReducedChartCoordinate S i true := by
    change lid (1 ⊗ₜ[Chart] curvilinearReducedChartCoordinate S i true) = _
    rw [Algebra.TensorProduct.lid_tmul]
    exact one_smul Chart (curvilinearReducedChartCoordinate S i true)
  have hMap : lid.toRingHom.comp (algebraMap Chart (orderedChartFiberRing S D Chart)) =
      algebraMap Chart Reduced := RingHom.ext (fun a ↦ lid.commutes a)
  let y (j : Fin n) := orderedChartFiberCoordinate S D Chart ((⟨j⟩ : OrderedLabel.{u} n), true)
  have hFin : splittingProduct y =
      (curvilinearMonicPolynomial Chart (curvilinearColumnVerticalCoefficients S hn)).map
        (algebraMap Chart (orderedChartFiberRing S D Chart)) :=
    ((Equiv.ulift.symm : Fin n ≃ OrderedLabel.{u} n).prod_comp
      (fun i ↦ Polynomial.X - Polynomial.C (orderedChartFiberCoordinate S D Chart (i, true)))).trans h
  have hLift := congrArg (Polynomial.map lid.toRingHom) hFin
  change (splittingProduct y).map lid.toRingHom = _ at hLift
  rw [Polynomial.map_map, hMap] at hLift
  have hProduct := (splittingProduct_map lid.toRingHom y).symm.trans hLift
  have hy : lid.toRingHom ∘ y = fun j : Fin n ↦ curvilinearReducedChartCoordinate S
      (⟨j⟩ : OrderedLabel.{u} n) true := by
    funext j
    exact hCoord ⟨j⟩
  rwa [hy] at hProduct

include hn in
/-- Over the Hilbert chart the vertical coordinates determine all algebra maps from the
reduced ordered curvilinear chart. -/
theorem curvilinearReducedChart_algHom_ext {A : Type*} [CommRing A] [Algebra Chart A]
    {f g : Reduced →ₐ[Chart] A}
    (h : ∀ i : OrderedLabel.{u} n, f (curvilinearReducedChartCoordinate S i true) =
      g (curvilinearReducedChartCoordinate S i true)) : f = g := by
  let q := (Ideal.Quotient.mk (nilradical (orderedChartRing S D))).comp
    (orderedChartPolynomialEval S D)
  have hsurj : Function.Surjective q :=
    Ideal.Quotient.mk_surjective.comp (orderedChartPolynomialEval_surjective S D)
  have hEval (m : Reduced →ₐ[Chart] A) (i : OrderedLabel.{u} n) :
      m (curvilinearReducedChartCoordinate S i false) =
        (curvilinearPolynomial Chart (curvilinearColumnHorizontalCoefficients S hn)).eval₂
          (algebraMap Chart A) (m (curvilinearReducedChartCoordinate S i true)) := by
    rw [curvilinearReducedChart_x_eq_eval S hn i, Polynomial.eval_map]
    change m.toRingHom (_ : Reduced) = _
    rw [Polynomial.hom_eval₂, show m.toRingHom.comp (algebraMap Chart Reduced) = algebraMap Chart A
      from RingHom.ext (fun a ↦ m.commutes a)]
    rfl
  have hcomp : f.toRingHom.comp q = g.toRingHom.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [q, RingHom.comp_apply, orderedChartPolynomialEval, MvPolynomial.eval₂Hom_C]
      change f (algebraMap Chart Reduced a) = g (algebraMap Chart Reduced a)
      rw [f.commutes, g.commutes]
    · rintro ⟨i, b⟩
      simp only [q, RingHom.comp_apply, orderedChartPolynomialEval, MvPolynomial.eval₂Hom_X']
      change f (curvilinearReducedChartCoordinate S i b) = g (curvilinearReducedChartCoordinate S i b)
      cases b
      · rw [hEval, hEval, h i]
      · exact h i
  ext a
  obtain ⟨p, rfl⟩ := hsurj a
  exact DFunLike.congr_fun hcomp p

end QtSelection.Geometry.Column
