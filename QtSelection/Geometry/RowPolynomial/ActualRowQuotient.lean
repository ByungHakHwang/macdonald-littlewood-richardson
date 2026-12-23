import QtSelection.Geometry.RowPolynomial.ChartTautologicalRows
import QtSelection.Geometry.RowPolynomial.ChartRowLabelEvaluation
import QtSelection.Geometry.RowPolynomial.NamedRowQuotient
import QtSelection.Geometry.RowPolynomial.RowBasisResolventElement

/-!
# The monomial row basis of the actual tautological algebra

Transporting the Ferrers basis to the iterated polynomial presentation
preserves the determinant. The two plane generators on a labelled copy
are the actual coordinates used in the ordered algebra.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

variable (K : Type u) [CommRing K] {n height : ℕ}
variable (D : FerrersIndex.{u} n) (hn : 0 < n)
set_option quotPrecheck false
set_option hygiene false
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Taut" => Plane (R := Chart) ⧸ orderedChartTautologicalIdeal K D
local notation "TautR" => R ⊗[Chart] Taut
local notation "Basis" => Module.Basis.baseChange R (orderedChartTautologicalBasis K D)
local notation "RowQuotient" => (Polynomial (Polynomial R) ⧸ RowPolynomials.ideal rows)
set_option hygiene true

variable (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]

variable (rows : RowPolynomials R height)

private abbrev RowCell := Σ i : Fin height, Fin (rows.polynomial i).natDegree

/-- The iterated row-polynomial presentation of the actual tautological quotient. -/
def tautologicalRowPolynomialEquiv
    (hI : (homEquivChartIdeal (exponents := ferrersWords D)
      (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) R)).val = rows.namedIdeal) :
    TautR ≃ₐ[R] RowQuotient :=
  (tautologicalRowQuotientEquiv K D hn R rows hI).trans rows.namedQuotientRowEquiv

variable (hI : (homEquivChartIdeal (exponents := ferrersWords D)
  (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) R)).val = rows.namedIdeal)

local notation "E" => tautologicalRowPolynomialEquiv K D hn R rows hI
local notation:max "lab" l:max => reducedOrderedChartLabelMapBaseChange K D R hn l

variable (idx : OrderedLabel.{u} n ≃ RowCell R rows)
  (hIdx : ∀ l, ferrersWords D l = ((idx l).2.val, (idx l).1.val))

include hIdx in
private theorem tautologicalRowPolynomialEquiv_basis (l : OrderedLabel.{u} n) :
    E (Basis l) = rows.quotientBasis (idx l) := by
  rw [tautologicalRowPolynomialEquiv, AlgEquiv.trans_apply,
    tautologicalRowQuotientEquiv_ferrersBasis K D hn R rows hI l,
    hIdx l, rows.namedQuotientRowEquiv_mk_basis]

include hIdx in
/-- The determinant computed by actual chart alternation agrees with the
determinant in the standard monomial row basis. -/
theorem tautologicalRowPolynomialEquiv_basis_det (v : RowCell R rows → RowQuotient) :
    (Basis).det (fun l ↦ (E).symm (v (idx l))) = rows.quotientBasis.det v := by
  classical
  have hBasis : ((Basis).map (E).toLinearEquiv).reindex idx = rows.quotientBasis := by
    ext j
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    change E (Basis (idx.symm j)) = rows.quotientBasis j
    rw [tautologicalRowPolynomialEquiv_basis K D hn R rows hI idx hIdx, Equiv.apply_symm_apply]
  rw [← hBasis, Module.Basis.det_reindex, Module.Basis.det_map]
  rfl

/-- The horizontal coordinate is evaluated at the chosen label. -/
theorem tautologicalRowPolynomialEquiv_symm_horizontal_eval (l : OrderedLabel.{u} n) :
    lab l ((E).symm rows.rowHorizontal) = orderedChartFiberCoordinate K D R (l, false) := by
  have h : rows.namedQuotientRowEquiv
      (Ideal.Quotient.mk rows.namedIdeal (MvPolynomial.X .x)) = rows.rowHorizontal := by
    simpa only [word, pow_one, pow_zero, mul_one, Polynomial.monomial_zero_left, rowHorizontal]
      using rows.namedQuotientRowEquiv_mk_word 0 1
  rw [← h, tautologicalRowPolynomialEquiv, AlgEquiv.symm_trans_apply,
    AlgEquiv.symm_apply_apply,
    tautologicalRowQuotientEquiv_symm_mk_eval K D hn R rows hI l]
  exact MvPolynomial.aeval_X _ _

/-- The vertical coordinate is evaluated at the chosen label. -/
theorem tautologicalRowPolynomialEquiv_symm_vertical_eval (l : OrderedLabel.{u} n) :
    lab l ((E).symm rows.rowVertical) = orderedChartFiberCoordinate K D R (l, true) := by
  have h : rows.namedQuotientRowEquiv
      (Ideal.Quotient.mk rows.namedIdeal (MvPolynomial.X .y)) = rows.rowVertical := by
    simpa only [word, pow_one, pow_zero, one_mul, Polynomial.monomial_one_one_eq_X, rowVertical]
      using rows.namedQuotientRowEquiv_mk_word 1 0
  rw [← h, tautologicalRowPolynomialEquiv, AlgEquiv.symm_trans_apply,
    AlgEquiv.symm_apply_apply,
    tautologicalRowQuotientEquiv_symm_mk_eval K D hn R rows hI l]
  exact MvPolynomial.aeval_X _ _

/-- Constants retain their values when evaluated at a label. -/
theorem tautologicalRowPolynomialEquiv_symm_const_eval (l : OrderedLabel.{u} n) (r : R) :
    lab l ((E).symm (rows.rowConstant r)) =
      algebraMap R (orderedChartFiberRing K D R) r := by
  let f : RowQuotient →ₐ[R] orderedChartFiberRing K D R :=
    (lab l).comp (E).symm.toAlgHom
  have h := f.commutes r
  exact h

include hIdx in
/-- A standard monomial not replaced by a resolvent evaluates to the
corresponding monomial in the named label coordinates. -/
theorem tautologicalRowPolynomialEquiv_symm_basis_eval (l : OrderedLabel.{u} n) :
    lab l ((E).symm (rows.quotientBasis (idx l))) =
      orderedChartFiberCoordinate K D R (l, false) ^ (ferrersWords D l).1 *
        orderedChartFiberCoordinate K D R (l, true) ^ (ferrersWords D l).2 := by
  rw [← tautologicalRowPolynomialEquiv_basis K D hn R rows hI idx hIdx l,
    AlgEquiv.symm_apply_apply, Module.Basis.baseChange_apply, orderedChartTautologicalBasis,
    ChartIdeal.basis_apply, reducedOrderedChartLabelMapBaseChange_one_tmul_mk K D R hn l]
  simp only [word, map_mul, map_pow, MvPolynomial.map_X, orderedChartFiberLabelEval,
    MvPolynomial.aeval_X]

end QtSelection.Geometry.RowPolynomials
