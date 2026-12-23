import QtSelection.Geometry.RowPolynomial.ActualRowSchurAlternation
import QtSelection.Geometry.RowPolynomial.ChartRowResolvent
import QtSelection.Geometry.RowPolynomial.OrderedMatchingBaseChange
import QtSelection.Geometry.RowPolynomial.RowChartAlternationBaseChange
import QtSelection.Geometry.RowPolynomial.RowFerrersBasisIndex
import QtSelection.Geometry.RowPolynomial.RowLocalizationUnits

/-!
# The localized fixed multiplier and the actual input determinant

Mark the last-cell labels of the selected rows, choose the common
horizontal inverses and transport the fixed staircase multiplier from the
original coefficient ring. The resulting functional extracts the selected
row product.
-/

noncomputable section

open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable RowPolynomial

universe u

variable (K : Type u) [Field K] {n height s : ℕ}
variable (D : FerrersIndex.{u} n) (hn : 0 < n)
set_option quotPrecheck false
set_option hygiene false
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Ordered" => reducedOrderedChartRing K D
local notation "AR" => orderedChartFiberRing K D R
local notation "AS" => orderedChartFiberRing K D S
local notation "extend" => Algebra.TensorProduct.cancelBaseChange Chart R S S Ordered
local notation "u₀" => (algebraMap R[X] S (Polynomial.X : R[X]))
set_option hygiene true

variable (R S : Type u) [CommRing R] [CommRing S] [Nontrivial S]
  [Algebra K R] [Algebra K S] [Algebra ℚ S] [Algebra R S] [Algebra R[X] S]
  [IsScalarTower K R S] [IsScalarTower R R[X] S]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords D)) S]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) S]
  [IsScalarTower (CoordinateRing K (ferrersWords D)) R S]

open Classical in
/-- The actual localized input chart supplies the normalized single-block
determinant value and its fixed multiplier over the original base. -/
theorem localizedOrderedChart_exists_schurFunctional
    (rows : RowPolynomials R height)
    (hI : (homEquivChartIdeal (exponents := ferrersWords D)
      (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) R)).val = rows.namedIdeal)
    (hDegree : ∀ i : ℕ, (rows.polynomial i).natDegree = D.down.val.rowLen i)
    (Δ : R[X]) [IsLocalization.Away Δ S] (hΔ : rows.polynomial 0 ∣ Δ)
    (a : Module.Dual Chart Ordered)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap =
      orderedChartAlternate K D)
    (sel : Fin s ↪ Fin height) (shape : YoungDiagram) (hShape : shape.colLen 0 ≤ s)
    (hRows : ∀ i, (sel i).val = shape.betaNumber s i)
    (hPos : ∀ i, 0 < (rows.polynomial (sel i)).natDegree) :
    ∃ (label : Fin s ↪ OrderedLabel.{u} n) (fixed : AR) (w : AS) (v : S),
      w * (∏ i : Fin s, (algebraMap S AS u₀ -
        orderedChartFiberCoordinate K D S (label i, false))) = 1 ∧
      algebraMap R[X] S (∏ i : Fin s, rows.polynomial (shape.betaNumber s i)) * v = 1 ∧
      ∀ tested, Module.Dual.baseChange S a
        ((extend ((1 : S) ⊗ₜ[R] fixed) * w) *
          rowSchurValue S (fun i ↦ orderedChartFiberCoordinate K D S (label i, true)) tested) =
        if tested = shape then v else 0 := by
  classical
  let r := rows.map (algebraMap R S)
  have hIS : (homEquivChartIdeal (exponents := ferrersWords D)
      (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) S)).val = r.namedIdeal :=
    chartIdeal_eq_namedIdeal_baseChange K D R S hn rows hI
  have hDeg (i : ℕ) : (r.polynomial i).natDegree = D.down.val.rowLen i := by
    change ((rows.polynomial i).map (algebraMap R S)).natDegree = _
    rw [(rows.monic i).natDegree_map, hDegree]
  have hp (i : Fin s) : 0 < (r.polynomial (sel i)).natDegree := by
    change 0 < ((rows.polynomial (sel i)).map (algebraMap R S)).natDegree
    rw [(rows.monic _).natDegree_map]
    exact hPos i
  obtain ⟨t, e, _, hLeft, hRight⟩ := r.exists_rowLastLabelSplit D hDeg sel hp
  let idx := r.rowCellIndexEquiv D hDeg
  have hIdx (l : OrderedLabel.{u} n) : ferrersWords D l = ((idx l).2.val, (idx l).1.val) :=
    r.ferrersWords_rowCellIndexEquiv D hDeg l
  let label : Fin s ↪ OrderedLabel.{u} n :=
    ⟨fun i ↦ e (Sum.inl i), fun _ _ h ↦ Sum.inl.inj (e.injective h)⟩
  have hF (i : ℕ) : IsUnit ((r.polynomial i).eval u₀) :=
    isUnit_localizedRows_eval rows Δ hΔ i
  let unit (i : ℕ) := (hF i).unit
  have hUnit (i : ℕ) : (unit i : S) = (r.polynomial i).eval u₀ := (hF i).unit_spec
  have hFac (i : OrderedLabel.{u} n) :
      IsUnit (algebraMap S AS u₀ - orderedChartFiberCoordinate K D S (i, false)) :=
    orderedChartFiber_isUnit_sub_horizontal K D hn r hIS u₀ (hF 0) i
  let inv (i : OrderedLabel.{u} n) : AS := (↑((hFac i).unit⁻¹) : AS)
  have hInv (i : OrderedLabel.{u} n) :
      inv i * (algebraMap S AS u₀ - orderedChartFiberCoordinate K D S (i, false)) = 1 := by
    rw [← (hFac i).unit_spec]
    exact Units.inv_mul _
  let w := ∏ i : Fin s, inv (label i)
  let v := ∏ i : Fin s, (↑(unit (sel i).val)⁻¹ : S)
  let fixed : AR :=
    (∏ i : Fin s, orderedChartFiberCoordinate K D R (label i, true) ^ (s - 1 - i.val)) *
      ∏ i : Fin t,
        orderedChartFiberCoordinate K D R (e (Sum.inr i), false) ^ (ferrersWords D (e (Sum.inr i))).1 *
        orderedChartFiberCoordinate K D R (e (Sum.inr i), true) ^ (ferrersWords D (e (Sum.inr i))).2
  refine ⟨label, fixed, w, v, ?_, ?_, ?_⟩
  · dsimp only [w]
    rw [← Finset.prod_mul_distrib]
    simp only [hInv, Finset.prod_const_one]
  · dsimp only [v]
    rw [map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [← (eval_map_eq_algebraMap (S := S) (rows.polynomial (shape.betaNumber s i))),
      ← hRows i]
    change (r.polynomial (sel i)).eval u₀ * (↑(unit (sel i).val)⁻¹ : S) = 1
    rw [← hUnit, Units.mul_inv]
  · intro tested
    let j : AR →ₐ[R] AS := ((extend).toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
    have hCoord (l : OrderedLabel.{u} n × Bool) :
        j (orderedChartFiberCoordinate K D R l) = orderedChartFiberCoordinate K D S l := by
      change extend ((1 : S) ⊗ₜ[R] orderedChartFiberCoordinate K D R l) = _
      rw [orderedChartFiberCoordinate_cancelBaseChange_tmul, one_smul]
    change Module.Dual.baseChange S a ((j fixed * w) *
        rowSchurValue S (fun i ↦ orderedChartFiberCoordinate K D S (label i, true)) tested) = _
    simp only [fixed, map_mul, map_prod, map_pow, hCoord]
    unfold rowSchurValue
    rw [eq_comm (a := tested) (b := shape)]
    have hd := orderedChartFiberAlternate_schurRowProduct K D hn S r hIS a ha u₀ inv hInv
      unit hUnit idx hIdx e sel hLeft hRight shape tested hShape hRows hp
    refine Eq.trans ?_ hd
    congr 1
    dsimp only [label, w]
    ac_rfl

end QtSelection.Geometry.RowPolynomials
