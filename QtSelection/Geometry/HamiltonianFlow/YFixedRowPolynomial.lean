import QtSelection.Geometry.HamiltonianFlow.YFixedWordOrbit
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.StandardCharts
import QtSelection.Geometry.RowPolynomial

/-!
# Row polynomials on a vertically fixed Ferrers chart
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart MonomialChart.Atlas MonomialChart.Representable
open QuadraticChart (Plane PlaneVar)
open Polynomial

variable {n : ℕ} (D : FerrersIndex n)

local notation "W" => ferrersWords D
local notation "μ" => D.down.val

private theorem ferrersWord_lt_rowLen (j : ULift (Fin n)) : (W j).1 < (μ).rowLen (W j).2 :=
  YoungDiagram.mem_iff_lt_rowLen.mp ((mem_range_ferrersWords_iff D (W j)).mp (Set.mem_range_self j))

private theorem exists_ferrersWord_of_lt_rowLen {a i : ℕ} (ha : a < (μ).rowLen i) :
    ∃ j, W j = (a, i) :=
  (mem_range_ferrersWords_iff D (a, i)).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr ha)

/-- The plane polynomial `y^i p(x)` associated to a univariate row equation. -/
def planeRow (i : ℕ) (p : ℂ[X]) : Plane (R := ℂ) :=
  Polynomial.aeval (MvPolynomial.X PlaneVar.x) p * MvPolynomial.X PlaneVar.y ^ i

theorem planeRow_C_mul_X_pow (i a : ℕ) (c : ℂ) :
    planeRow i (C c * X ^ a) = c • word (a, i) := by
  simp only [planeRow, word, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc]

private theorem planeRow_mul (i : ℕ) (p q : ℂ[X]) :
    planeRow i (p * q) = Polynomial.aeval (MvPolynomial.X PlaneVar.x) p * planeRow i q := by
  simp only [planeRow, map_mul, mul_assoc]

private theorem planeRow_succ (i : ℕ) (p : ℂ[X]) :
    planeRow (i + 1) p = MvPolynomial.X PlaneVar.y * planeRow i p := by
  simp only [planeRow, pow_succ]
  ac_rfl

private theorem planeRow_sub (i : ℕ) (p q : ℂ[X]) :
    planeRow i (p - q) = planeRow i p - planeRow i q := by
  simp only [planeRow, map_sub, sub_mul]

theorem planeRow_sum {τ : Type*} (s : Finset τ) (i : ℕ) (p : τ → ℂ[X]) :
    planeRow i (∑ j ∈ s, p j) = ∑ j ∈ s, planeRow i (p j) := by
  simp only [planeRow, map_sum, Finset.sum_mul]

/-- The unique monic relation at the end of a Ferrers row, read from the
coordinates of the first monomial outside it. -/
def ferrersRowPolynomial (P : MatrixPoint ℂ W) (i : ℕ) : ℂ[X] :=
  X ^ (μ).rowLen i - ∑ j ∈ Finset.univ.filter (fun j ↦ (W j).2 = i),
    C (P.toOperators.orbit (word ((μ).rowLen i, i)) j) * X ^ (W j).1

/-- The row degrees are the degrees of the Ferrers chart. -/
def ferrersRowPolynomial_monicDegreeEq (P : MatrixPoint ℂ W) (i : ℕ) :
    MonicDegreeEq ℂ ((μ).rowLen i) := by
  refine ⟨ferrersRowPolynomial D P i, ?_⟩
  have hCoeff (a : ℕ) (ha : (μ).rowLen i ≤ a) :
      (∑ j ∈ Finset.univ.filter (fun j ↦ (W j).2 = i),
        C (P.toOperators.orbit (word ((μ).rowLen i, i)) j) * X ^ (W j).1 : ℂ[X]).coeff a = 0 := by
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    have hJ := (Finset.mem_filter.mp hj).2
    have hlt := ferrersWord_lt_rowLen D j
    rw [hJ] at hlt
    rw [coeff_C_mul_X_pow]
    simp [show a ≠ (W j).1 by omega]
  constructor
  · unfold ferrersRowPolynomial
    rw [coeff_sub, hCoeff _ le_rfl, sub_zero]
    simp [coeff_X_pow]
  · intro a ha
    unfold ferrersRowPolynomial
    rw [coeff_sub, hCoeff _ ha.le, sub_zero]
    simpa [coeff_X_pow] using (ne_of_gt ha)

private theorem ferrersRowPolynomial_tail (P : MatrixPoint ℂ W) (i : ℕ) (hi : (μ).colLen 0 ≤ i) :
    ferrersRowPolynomial D P i = 1 := by
  have hlen : (μ).rowLen i = 0 := by
    by_contra h
    have hm : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
    exact (not_lt_of_ge hi) (YoungDiagram.mem_iff_lt_colLen.mp hm)
  have hEmpty : (Finset.univ.filter (fun j ↦ (W j).2 = i)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hJ := (Finset.mem_filter.mp hj).2
    have hlt := ferrersWord_lt_rowLen D j
    rw [hJ, hlen] at hlt
    exact Nat.not_lt_zero _ hlt
  simp [ferrersRowPolynomial, hlen, hEmpty]

/-- The monic computed row relation belongs to the fixed plane ideal. -/
theorem planeRow_ferrersRowPolynomial_mem (P : MatrixPoint ℂ W)
    (hStable : ∀ t : ℂˣ, Set.MapsTo (namedChartPlaneScale 1 t)
      (P.toOperators.ideal : Set (Plane (R := ℂ))) P.toOperators.ideal) (i : ℕ) :
    planeRow i (ferrersRowPolynomial D P i) ∈ P.toOperators.ideal := by
  classical
  apply (P.toOperators.mem_ideal_iff_orbit_eq_zero _).mpr
  let c := P.toOperators.orbit (word ((μ).rowLen i, i))
  unfold ferrersRowPolynomial
  rw [planeRow_sub, planeRow_sum]
  have hx : planeRow i (X ^ (μ).rowLen i) = word ((μ).rowLen i, i) := by
    simp [planeRow, word]
  rw [hx, map_sub, map_sum]
  have hEach (j : ULift (Fin n)) (hj : j ∈ Finset.univ.filter (fun j ↦ (W j).2 = i)) :
      P.toOperators.orbit (planeRow i (C (c j) * X ^ (W j).1)) = c j • Pi.basisFun ℂ _ j := by
    have hJ := (Finset.mem_filter.mp hj).2
    rw [planeRow_C_mul_X_pow, ← hJ, Prod.eta, map_smul, Operators.orbit_word]
  have hAll : ∑ j ∈ Finset.univ.filter (fun j ↦ (W j).2 = i),
        c j • Pi.basisFun ℂ _ j = c := by
    funext j
    by_cases hj : (W j).2 = i
    · simp [Pi.basisFun_apply, Pi.single_apply, mul_ite, hj]
    · have hz : c j = 0 := wordOrbit_coord_eq_zero_of_yStable P hStable _ _ _ (Ne.symm hj)
      simp [Pi.basisFun_apply, Pi.single_apply, mul_ite, hj, hz]
  change c - (∑ j ∈ Finset.univ.filter (fun j ↦ (W j).2 = i),
    P.toOperators.orbit (planeRow i (C (c j) * X ^ (W j).1))) = 0
  rw [Finset.sum_congr rfl hEach, hAll, sub_self]


private theorem eq_zero_of_planeRow_mem_of_degree_lt (P : MatrixPoint ℂ W)
    (i : ℕ) (p : ℂ[X]) (hp : p.natDegree < (μ).rowLen i)
    (hmem : planeRow i p ∈ P.toOperators.ideal) : p = 0 := by
  classical
  have hOrbit := (P.toOperators.mem_ideal_iff_orbit_eq_zero _).mp hmem
  conv at hOrbit => lhs; rw [Polynomial.as_sum_range_C_mul_X_pow' p hp]
  rw [planeRow_sum, map_sum] at hOrbit
  apply Polynomial.ext
  intro k
  change p.coeff k = 0
  by_cases hk : k < (μ).rowLen i
  · obtain ⟨j, hj⟩ := exists_ferrersWord_of_lt_rowLen D hk
    have hWord (a : ℕ) (ha : a ∈ Finset.range ((μ).rowLen i)) :
        P.toOperators.orbit (planeRow i (C (p.coeff a) * X ^ a)) j =
          if a = k then p.coeff a else 0 := by
      obtain ⟨l, hl⟩ := exists_ferrersWord_of_lt_rowLen D (Finset.mem_range.mp ha)
      rw [planeRow_C_mul_X_pow, ← hl, map_smul, Operators.orbit_word,
        Pi.smul_apply, Pi.basisFun_apply, Pi.single_apply, smul_eq_mul]
      have hEq : j = l ↔ a = k := by
        constructor
        · intro h
          have he := congrArg W h
          rw [hj, hl] at he
          exact (congrArg Prod.fst he).symm
        · rintro rfl
          exact (ferrersWords_injective D) (hj.trans hl.symm)
      simp [hEq]
    have hx := congrFun hOrbit j
    change (∑ a ∈ Finset.range ((μ).rowLen i),
      P.toOperators.orbit (planeRow i (C (p.coeff a) * X ^ a))) j = 0 at hx
    rw [Finset.sum_apply, Finset.sum_congr rfl hWord] at hx
    simpa [Finset.mem_range.mpr hk] using hx
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_le (not_lt.mp hk))

/-- The vertically fixed ideal cuts out precisely the multiples of the
computed monic polynomial in a given row. -/
theorem planeRow_mem_iff_ferrersRowPolynomial_dvd (P : MatrixPoint ℂ W)
    (hStable : ∀ t : ℂˣ, Set.MapsTo (namedChartPlaneScale 1 t)
      (P.toOperators.ideal : Set (Plane (R := ℂ))) P.toOperators.ideal) (i : ℕ) (p : ℂ[X]) :
    planeRow i p ∈ P.toOperators.ideal ↔ ferrersRowPolynomial D P i ∣ p := by
  let q := ferrersRowPolynomial D P i
  have hq : planeRow i q ∈ P.toOperators.ideal := planeRow_ferrersRowPolynomial_mem D P hStable i
  have hQM : q.Monic := (ferrersRowPolynomial_monicDegreeEq D P i).monic
  have hQD : q.natDegree = (μ).rowLen i := (ferrersRowPolynomial_monicDegreeEq D P i).natDegree
  change _ ↔ q ∣ p
  constructor
  · intro hp
    by_cases hOne : q = 1
    · rw [hOne]; exact one_dvd _
    rw [← modByMonic_eq_zero_iff_dvd hQM]
    apply eq_zero_of_planeRow_mem_of_degree_lt D P i _
    · rw [← hQD]
      exact natDegree_modByMonic_lt p hQM hOne
    · rw [modByMonic_eq_sub_mul_div, planeRow_sub, mul_comm q, planeRow_mul]
      exact P.toOperators.ideal.sub_mem hp (P.toOperators.ideal.mul_mem_left _ hq)
  · rintro ⟨r, rfl⟩
    rw [mul_comm q, planeRow_mul]
    exact P.toOperators.ideal.mul_mem_left _ hq

/-- The actual fixed chart supplies a monic chain of row polynomials with
the prescribed degrees, including the unit tail. -/
def rowPolynomialsOfFixedChart (P : MatrixPoint ℂ W)
    (hStable : ∀ t : ℂˣ, Set.MapsTo (namedChartPlaneScale 1 t)
      (P.toOperators.ideal : Set (Plane (R := ℂ))) P.toOperators.ideal) :
    RowPolynomials ℂ ((μ).colLen 0) where
  polynomial := ferrersRowPolynomial D P
  monic i := (ferrersRowPolynomial_monicDegreeEq D P i).monic
  adjacent_dvd i := (planeRow_mem_iff_ferrersRowPolynomial_dvd D P hStable (i + 1) _).mp <| by
    rw [planeRow_succ]
    exact P.toOperators.ideal.mul_mem_left _ (planeRow_ferrersRowPolynomial_mem D P hStable i)
  tail_eq_one := ferrersRowPolynomial_tail D P

end QtSelection.Geometry.HamiltonianFlow
