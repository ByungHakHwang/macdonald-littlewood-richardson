import QtSelection.Geometry.RowPolynomial.LocalShape
import QtSelection.Geometry.RowPolynomial.ParticleFiber

/-!
# Particle divisibility at every squarefree row point

If the first row is squarefree, every local shape has row lengths zero or
one. Its first-column length then determines exactly the rows containing
its centre. Thus over an algebraically closed field the split-cycle
divisibility applies at every such point.
-/

open scoped Polynomial

universe u

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

variable {K : Type u} [Field K] [IsAlgClosed K] {height n : ℕ}

omit [IsAlgClosed K] in
private theorem rowLen_localShape_le_one_of_squarefree (rows : RowPolynomials K height)
    (hSquarefree : Squarefree (rows.polynomial 0)) (a : K) (i : ℕ) :
    (rows.localShape a).rowLen i ≤ 1 := by
  have hTop : (rows.localShape a).rowLen 0 ≤ 1 := by
    rw [rows.rowLen_localShape]
    by_contra! h
    have hdiv : (Polynomial.X - Polynomial.C a) ^ 2 ∣ rows.polynomial 0 :=
      (Polynomial.le_rootMultiplicity_iff (rows.monic 0).ne_zero).mp h
    exact Polynomial.not_isUnit_X_sub_C a (hSquarefree _ (by simpa only [pow_two] using hdiv))
  exact ((rows.localShape a).rowLen_anti 0 i (Nat.zero_le i)).trans hTop

private theorem row_polynomial_eq_prod_centres_of_squarefree (rows : RowPolynomials K height)
    (hSquarefree : Squarefree (rows.polynomial 0)) (i : ℕ) :
    rows.polynomial i =
      ∏ j ∈ (Finset.univ : Finset ↥rows.centres).filter
        (fun j ↦ i < (rows.localShape j.val).colLen 0), (Polynomial.X - Polynomial.C j.val) := by
  classical
  rw [rows.polynomial_eq_prod_localFactors (s := rows.centres) (by rfl) i (IsAlgClosed.splits _)]
  rw [← Finset.prod_coe_sort (s := rows.centres) (f := fun a ↦
    (Polynomial.X - Polynomial.C a) ^ (rows.localShape a).rowLen i), Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  have hiff : i < (rows.localShape j.val).colLen 0 ↔ 0 < (rows.localShape j.val).rowLen i :=
    YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen
  have hle := rowLen_localShape_le_one_of_squarefree rows hSquarefree j.val i
  split_ifs with hpos
  · have h1 : (rows.localShape j.val).rowLen i = 1 := by
      have := hiff.mp hpos
      omega
    rw [h1, pow_one]
  · have h0 : (rows.localShape j.val).rowLen i = 0 := by
      have := hiff.not.mp hpos
      omega
    rw [h0, pow_zero]

/-- The actual isospectral fibre over any row point whose first row has
distinct roots satisfies the particle polynomial divisibility. -/
theorem orderedChartFiber_dvd_particleNumerator_of_squarefree_first_row
    (S : Type u) [CommRing S] [Algebra S K]
    (rows : RowPolynomials K height) (D : FerrersIndex.{u} n)
    [Algebra (CoordinateRing S (ferrersWords D)) K]
    [IsScalarTower S (CoordinateRing S (ferrersWords D)) K] (hn : 0 < n)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom S (CoordinateRing S (ferrersWords D)) K)).val =
      rows.namedIdeal)
    (hSquarefree : Squarefree (rows.polynomial 0))
    {m : ℕ} (label : Fin m ↪ OrderedLabel.{u} n) (μ : YoungDiagram) :
    (∏ i : Fin m, (Polynomial.X -
      Polynomial.C (orderedChartFiberCoordinate S D K (label i, false)))) ∣
      Polynomial.C (MvPolynomial.aeval
        (fun i ↦ orderedChartFiberCoordinate S D K (label i, true))
        (TauCeti.diagramSchurPoly m K μ)) *
        ∏ i : Fin m, (rows.polynomial (μ.betaNumber m i.val)).map
          (algebraMap K (orderedChartFiberRing S D K)) := by
  let z : ↥rows.centres → K := Subtype.val
  let h (j : ↥rows.centres) := (rows.localShape j.val).colLen 0
  refine orderedChartFiber_dvd_particleNumerator_of_split_rows_over S rows D hn hI z h
    Subtype.val_injective (fun j ↦ ?_) (fun j ↦ rows.colLen_localShape_le j.val)
    (fun i ↦ row_polynomial_eq_prod_centres_of_squarefree rows hSquarefree i) label μ
  apply YoungDiagram.mem_iff_lt_colLen.mp
  apply YoungDiagram.mem_iff_lt_rowLen.mpr
  rw [rows.rowLen_localShape]
  exact (Polynomial.rootMultiplicity_pos (rows.monic 0).ne_zero).mpr ((rows.mem_centres j.val).mp j.prop)

end QtSelection.Geometry.RowPolynomials
