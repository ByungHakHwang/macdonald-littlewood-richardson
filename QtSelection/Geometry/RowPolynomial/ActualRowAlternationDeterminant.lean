import QtSelection.Geometry.RowPolynomial.ActualRowQuotient
import QtSelection.Geometry.RowPolynomial.RowBasisSchurDeterminant
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberAlternation

/-!
# The determinant of actual labelled row resolvents

The chosen labels index the last cells of the marked rows. After passing
from beta-number powers to vectors in the tautological quotient, their
alternation is the determinant in the standard monomial row basis.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

variable {height s : ℕ}

private def betaTarget (sel : Fin s ↪ Fin height) (shape : YoungDiagram) (r : Fin height) : ℕ := by
  classical
  exact if h : r ∈ Set.range sel then shape.betaNumber s (Classical.choose h : Fin s).val else r.val

private theorem betaTarget_selected (sel : Fin s ↪ Fin height) (shape : YoungDiagram) (i : Fin s) :
    betaTarget sel shape (sel i) = shape.betaNumber s i := by
  unfold betaTarget
  have hi : sel i ∈ Set.range sel := ⟨i, rfl⟩
  rw [dite_eq_left hi, sel.injective (Classical.choose_spec hi)]

variable (K : Type u) [Field K] {n t : ℕ}
variable (D : FerrersIndex.{u} n) (hn : 0 < n)
set_option quotPrecheck false
set_option hygiene false
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Taut" => Plane (R := Chart) ⧸ orderedChartTautologicalIdeal K D
local notation "Fiber" => orderedChartFiberRing K D R
local notation "E" => tautologicalRowPolynomialEquiv K D hn R rows hI
set_option hygiene true

variable (R : Type u) [CommRing R] [Nontrivial R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]

variable (rows : RowPolynomials R height)
variable (hI : (homEquivChartIdeal (exponents := ferrersWords D)
  (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) R)).val = rows.namedIdeal)

local notation:max "xx" l:max => orderedChartFiberCoordinate K D R (l, false)
local notation:max "yy" l:max => orderedChartFiberCoordinate K D R (l, true)
local notation:max "lab" l:max => reducedOrderedChartLabelMapBaseChange K D R hn l

include hI in
open Classical in
/-- The alternation of the product of the labelled resolvents is zero away
from the marked Schur shape. At that shape it is the inverse row product. -/
theorem orderedChartFiberAlternate_betaNumberRows
    (a : Module.Dual Chart (reducedOrderedChartRing K D))
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap =
      orderedChartAlternate K D)
    (u₀ : R) (inv : OrderedLabel.{u} n → Fiber)
    (hInv : ∀ l, inv l * (algebraMap R Fiber u₀ - xx l) = 1)
    (unit : ℕ → Rˣ) (hUnit : ∀ i, (unit i : R) = (rows.polynomial i).eval u₀)
    (idx : OrderedLabel.{u} n ≃ (Σ i : Fin height, Fin (rows.polynomial i).natDegree))
    (hIdx : ∀ l, ferrersWords D l = ((idx l).2.val, (idx l).1.val))
    (e : Fin s ⊕ Fin t ≃ OrderedLabel.{u} n) (sel : Fin s ↪ Fin height)
    (hLeft : ∀ i, (idx (e (Sum.inl i))).1 = sel i ∧
      (idx (e (Sum.inl i))).2.val + 1 = (rows.polynomial (idx (e (Sum.inl i))).1).natDegree)
    (hRight : ∀ i, ¬ ((idx (e (Sum.inr i))).1 ∈ Finset.univ.map sel ∧
      (idx (e (Sum.inr i))).2.val + 1 = (rows.polynomial (idx (e (Sum.inr i))).1).natDegree))
    (chosen tested : YoungDiagram)
    (hChosen : chosen.colLen 0 ≤ s) (hTested : tested.colLen 0 ≤ s)
    (hRows : ∀ i, (sel i).val = chosen.betaNumber s i)
    (hPos : ∀ i, 0 < (rows.polynomial (sel i)).natDegree) :
    (Module.Dual.baseChange R a)
      (((∏ i : Fin s, inv (e (Sum.inl i))) *
          ∏ i : Fin t, xx (e (Sum.inr i)) ^ (ferrersWords D (e (Sum.inr i))).1 *
            yy (e (Sum.inr i)) ^ (ferrersWords D (e (Sum.inr i))).2) *
        ∏ i : Fin s, yy (e (Sum.inl i)) ^ tested.betaNumber s i) =
      if chosen = tested then ∏ i : Fin s, (↑(unit (sel i).val)⁻¹ : R) else 0 := by
  classical
  let v := rows.rowResolventReplacement u₀ (Finset.univ.map sel) (betaTarget sel tested) unit
  let p (l : OrderedLabel.{u} n) := (E).symm (v (idx l))
  have hLeftVal (i : Fin s) :
      lab (e (Sum.inl i)) (p (e (Sum.inl i))) =
        inv (e (Sum.inl i)) * yy (e (Sum.inl i)) ^ tested.betaNumber s i := by
    let l := e (Sum.inl i)
    let b := tested.betaNumber s i
    have hV : v (idx l) = rows.rowResolventClass u₀ b (unit b) := by
      change rows.rowResolventReplacement u₀ (Finset.univ.map sel) (betaTarget sel tested) unit
        (idx l) = _
      rw [rowResolventReplacement]
      split
      · rw [(hLeft i).1, betaTarget_selected]
        rfl
      · rename_i hn'
        have hm : (idx l).1 ∈ Finset.univ.map sel := by
          rw [(hLeft i).1]
          exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
        exact (hn' ⟨hm, (hLeft i).2⟩).elim
    let f : (Polynomial (Polynomial R) ⧸ rows.ideal) →ₐ[R] Fiber :=
      (lab l).comp (E).symm.toAlgHom
    have h := congrArg f
      (rows.sub_rowHorizontal_mul_rowResolventClass u₀ b (unit b) (hUnit b))
    rw [map_mul f, map_sub f, map_pow f] at h
    change (lab l ((E).symm (rows.rowConstant u₀)) - lab l ((E).symm rows.rowHorizontal)) *
      lab l ((E).symm (rows.rowResolventClass u₀ b (unit b))) =
        lab l ((E).symm rows.rowVertical) ^ b at h
    rw [tautologicalRowPolynomialEquiv_symm_const_eval K D hn R rows hI l,
      tautologicalRowPolynomialEquiv_symm_horizontal_eval K D hn R rows hI l,
      tautologicalRowPolynomialEquiv_symm_vertical_eval K D hn R rows hI l] at h
    change lab l ((E).symm (v (idx l))) = inv l * yy l ^ b
    rw [hV, ← h, ← mul_assoc (inv l), hInv, one_mul]
  have hRightVal (i : Fin t) :
      lab (e (Sum.inr i)) (p (e (Sum.inr i))) =
        xx (e (Sum.inr i)) ^ (ferrersWords D (e (Sum.inr i))).1 *
          yy (e (Sum.inr i)) ^ (ferrersWords D (e (Sum.inr i))).2 := by
    let l := e (Sum.inr i)
    have hV : v (idx l) = rows.quotientBasis (idx l) := by
      change rows.rowResolventReplacement u₀ (Finset.univ.map sel) (betaTarget sel tested) unit
        (idx l) = _
      rw [rowResolventReplacement]
      split
      · rename_i him
        exact (hRight i him).elim
      · rfl
    change lab l ((E).symm (v (idx l))) = _
    rw [hV, tautologicalRowPolynomialEquiv_symm_basis_eval K D hn R rows hI idx hIdx l]
  have hProd :
      (∏ l, lab l (p l)) =
        (((∏ i : Fin s, inv (e (Sum.inl i))) *
          ∏ i : Fin t, xx (e (Sum.inr i)) ^ (ferrersWords D (e (Sum.inr i))).1 *
            yy (e (Sum.inr i)) ^ (ferrersWords D (e (Sum.inr i))).2) *
          ∏ i : Fin s, yy (e (Sum.inl i)) ^ tested.betaNumber s i) := by
    rw [← Fintype.prod_equiv e (fun q ↦ lab (e q) (p (e q))) _ (fun _ ↦ rfl), Fintype.prod_sum_type]
    simp only [hLeftVal, hRightVal, Finset.prod_mul_distrib]
    ac_rfl
  rw [← hProd, orderedChartFiberAlternate_product K D hn R a ha p,
    tautologicalRowPolynomialEquiv_basis_det K D hn R rows hI idx hIdx v]
  exact rows.det_rowResolventReplacement_schurShape u₀ sel (betaTarget sel tested) unit chosen tested
    hChosen hTested hRows (betaTarget_selected sel tested) hPos

end QtSelection.Geometry.RowPolynomials
