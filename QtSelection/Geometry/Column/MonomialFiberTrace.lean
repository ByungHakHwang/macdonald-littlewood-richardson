import QtSelection.Geometry.Column.ColumnMonomialPoint
import QtSelection.Geometry.Column.CoinvariantTracePolynomial
import QtSelection.Geometry.Column.GradedFiberComparison
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.MonomialFiberCharacter

/-!
# The graded trace of the one-column monomial fibre

The actual monomial fibre's horizontal degrees vanish. In vertical degree
(d), the label action is conjugate to that on the degree-(d) piece of the
ordinary coinvariant algebra. Evaluating its bivariate trace polynomial
therefore recovers the coinvariant trace polynomial at the vertical parameter.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open Character MonomialChart.Atlas MvPolynomial
open MonomialChart.Representable

universe u

variable (K : Type u) [Field K] {n : ℕ} (hn : 0 < n)

local notation "μ" => curvilinearColumnDiagram n
local notation "N" => YoungDiagram.card (curvilinearColumnDiagram n)
local notation "hN" => curvilinearColumnDiagram_card_pos hn
local notation "F" => monomialIsospectralFiberRing K μ
local notation "ev" => monomialIsospectralFiberEval K μ
local notation "E" => columnDiagramCoinvariantMonomialEquiv K hn
local notation "piece" => monomialIsospectralFiberHomogeneousSubmodule K μ
local notation "act" => monomialIsospectralFiberLabelRepresentationOnDegree K μ hN

private theorem columnMonomialFiberEval_eq :
    ev = AlgHom.comp (AlgEquiv.toAlgHom E : Coinvariant K N →ₐ[K] F) ((Ideal.Quotient.mkₐ K (coinvariantIdeal K N)).comp
      (verticalPolynomialProjection K N)) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  cases b
  · change aeval (monomialIsospectralFiberCoordinate K μ) (X (i, false)) =
      E ((Ideal.Quotient.mkₐ K (coinvariantIdeal K N)) (verticalPolynomialProjection K N (X (i, false))))
    rw [aeval_X, columnMonomialFiberCoordinate_x K hn, verticalPolynomialProjection_X_false, map_zero, map_zero]
  · change aeval (monomialIsospectralFiberCoordinate K μ) (X (i, true)) =
      E ((Ideal.Quotient.mkₐ K (coinvariantIdeal K N)) (verticalPolynomialProjection K N (X (i, true))))
    rw [aeval_X, verticalPolynomialProjection_X_true]
    exact (columnDiagramCoinvariantMonomialEquiv_coordinate K hn i).symm

include hn in
/-- Horizontal-positive graded pieces of an actual one-column fibre vanish. -/
theorem columnMonomialFiberPiece_eq_bot_of_horizontal_pos (h d : ℕ) (hh : 0 < h) :
    piece (h, d) = ⊥ :=
  gradedFiberComparison_eq_bot_of_horizontal_pos K (A := F) E ev (columnMonomialFiberEval_eq K hn) h d hh

local notation "down" => (Equiv.ulift : OrderedLabel N ≃ Fin N)

theorem trace_columnMonomialFiberVerticalPiece (σ : Equiv.Perm (OrderedLabel.{u} N)) (d : ℕ) :
    LinearMap.trace K _ (act (0, d) σ) =
      LinearMap.trace K _ (coinvariantHomogeneousRename K N (Equiv.permCongr down σ) d) := by
  let _ : Algebra (CoordinateRing K (ferrersWords (diagramFerrersIndex μ))) K := monomialChartPointAlgebra K μ
  let g : F →ₐ[K] F := orderedChartFiberRelabel K (diagramFerrersIndex μ) K σ
  exact gradedFiberComparison_trace K (A := F) E ev (columnMonomialFiberEval_eq K hn) g σ
    (monomialIsospectralFiberLabelRepresentation_eval K μ hN σ) d
    (fun _ h ↦ monomialIsospectralFiberLabelRepresentation_mem_homogeneous K μ hN σ _ h)

include hn in
private theorem columnMonomialFiberPiece_eq_bot_of_vertical_gt {d : ℕ} (hd : N * (N - 1) < d) :
    piece (0, d) = ⊥ := by
  change orderedQuotientHomogeneousSubmodule ev (0, d) = ⊥
  rw [← gradedFiberComparison_piece_eq K (A := F) E ev (columnMonomialFiberEval_eq K hn) d,
    coinvariantHomogeneousPiece_eq_bot_of_degree_gt K N hd, Submodule.map_bot]

/-- Evaluating the actual bivariate graded trace polynomial of a one-column
monomial fibre uses only the vertical parameter. -/
theorem eval_columnMonomialFiberTracePolynomial [Infinite K]
    (σ : Equiv.Perm (OrderedLabel.{u} N)) (a b : K) :
    eval (CycleForm.pencilWeights a b) (monomialIsospectralFiberTracePolynomial K μ hN σ) =
      (coinvariantTracePolynomial K N (Equiv.permCongr down σ)).eval b := by
  classical
  let support := (monomialIsospectralFiberHomogeneousSubmodule_finite_support K μ hN).toFinset
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun d ↦ (0, d), fun _ _ h ↦ congrArg Prod.snd h⟩
  let degrees := Finset.range (N * (N - 1) + 1)
  let term (m : ℕ × ℕ) : K :=
    LinearMap.trace K (piece m) (act m σ) * (a ^ m.1 * b ^ m.2)
  have hMem {m : ℕ × ℕ} : m ∈ support ↔ piece m ≠ ⊥ :=
    Set.Finite.mem_toFinset _
  have hSub : support ⊆ degrees.map emb := by
    rintro ⟨h, d⟩ hm
    have hh : h = 0 := by
      by_contra hd
      exact hMem.mp hm (columnMonomialFiberPiece_eq_bot_of_horizontal_pos K hn h d (Nat.pos_of_ne_zero hd))
    subst h
    refine Finset.mem_map.mpr ⟨d, Finset.mem_range.mpr ?_, rfl⟩
    rw [Nat.lt_succ_iff]
    by_contra hd
    exact hMem.mp hm (columnMonomialFiberPiece_eq_bot_of_vertical_gt K hn (lt_of_not_ge hd))
  have hZero (m : ℕ × ℕ) (_ : m ∈ degrees.map emb) (hm : m ∉ support) : term m = 0 := by
    have hBot : piece m = ⊥ := not_not.mp (hMem.not.mp hm)
    let _ : Subsingleton (piece m) := by
      rw [hBot]
      infer_instance
    unfold term
    rw [Subsingleton.elim (act m σ) 0, map_zero, zero_mul]
  calc
    _ = ∑ m ∈ support, term m := by
      unfold monomialIsospectralFiberTracePolynomial
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      simp only [term, map_mul, map_pow, eval_X, eval_C, CycleForm.pencilWeights_false,
        CycleForm.pencilWeights_true]
    _ = ∑ m ∈ degrees.map emb, term m := Finset.sum_subset hSub hZero
    _ = _ := by
      rw [Finset.sum_map, eval_coinvariantTracePolynomial_eq_sum]
      apply Finset.sum_congr rfl
      intro d _
      change LinearMap.trace K (piece (0, d)) (act (0, d) σ) * (a ^ (0 : ℕ) * b ^ d) = _
      rw [pow_zero, one_mul, trace_columnMonomialFiberVerticalPiece K hn σ d]

end QtSelection.Geometry.Column
