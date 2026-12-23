import QtSelection.LR.Hive.Bridge.Schur
import QtSelection.Diagram
import PartitionDivision.TauCeti.Combinatorics.Young.OfRowLens

/-!
# Adding Littlewood–Richardson triples row by row

At a common rank, adding normalized integer hives adds their boundary
lists. The hive count therefore gives both positivity at the row sum
and the local multiplicity-one step used in the smoothness proof.
-/

namespace QtSelection.LR

variable {ι : Type*}

private theorem rowLengths_antitone (centres : Finset ι)
    (diagrams : ι → YoungDiagram) (n : ℕ) :
    Antitone (fun r : Fin n => ∑ i ∈ centres, (diagrams i).rowLen r) :=
  fun r s hrs => Finset.sum_le_sum fun i _ => (diagrams i).rowLen_anti r s hrs

/-- Add the lengths of corresponding rows across a finite family of diagrams, padding
each diagram with zero rows. -/
def rowSum (centres : Finset ι) (diagrams : ι → YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (n := centres.sup (fun i => (diagrams i).colLen 0))
    (fun r => ∑ i ∈ centres, (diagrams i).rowLen r)
    (rowLengths_antitone centres diagrams _)

@[simp] theorem rowLen_rowSum (centres : Finset ι) (diagrams : ι → YoungDiagram) (r : ℕ) :
    (rowSum centres diagrams).rowLen r = ∑ i ∈ centres, (diagrams i).rowLen r := by
  unfold rowSum
  by_cases hr : r < centres.sup (fun i => (diagrams i).colLen 0)
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨r, hr⟩
  · have hr' := Nat.le_of_not_lt hr
    rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hr']
    symm
    exact Finset.sum_eq_zero fun i hi =>
      YoungDiagram.rowLen_eq_zero_of_colLen_le ((Finset.le_sup hi).trans hr')

/-- A common row bound for the summands is a row bound for their sum. -/
theorem colLen_rowSum_le (centres : Finset ι) (diagrams : ι → YoungDiagram) {n : ℕ}
    (fit : ∀ i ∈ centres, (diagrams i).colLen 0 ≤ n) :
    (rowSum centres diagrams).colLen 0 ≤ n := by
  unfold rowSum
  exact (YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (Finset.sup_le fit)

/-- The boundary lists of the three row sums are the sum of the local boundary lists. -/
theorem shapeBoundary_rowSum (n : ℕ) (centres : Finset ι)
    (lam mu nu : ι → YoungDiagram) :
    Hive.shapeBoundary n (rowSum centres lam) (rowSum centres mu) (rowSum centres nu) =
      ∑ i ∈ centres, Hive.shapeBoundary n (lam i) (mu i) (nu i) := by
  classical
  induction centres using Finset.induction_on with
  | empty => ext r <;> simp [Hive.shapeBoundary]
  | insert i centres hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    ext r <;> simp [Hive.shapeBoundary, Finset.sum_insert hi]

private theorem compatibleRank_exists (centres : Finset ι) (lam mu nu : ι → YoungDiagram) :
    ∃ n,
      (∀ i ∈ centres, (lam i).colLen 0 ≤ n ∧ (mu i).colLen 0 ≤ n ∧ (nu i).colLen 0 ≤ n) ∧
      (rowSum centres lam).colLen 0 ≤ n ∧ (rowSum centres mu).colLen 0 ≤ n ∧
        (rowSum centres nu).colLen 0 ≤ n := by
  let height (i : ι) := max ((lam i).colLen 0) (max ((mu i).colLen 0) ((nu i).colLen 0))
  let n := centres.sup height
  have fit (i : ι) (hi : i ∈ centres) :
      (lam i).colLen 0 ≤ n ∧ (mu i).colLen 0 ≤ n ∧ (nu i).colLen 0 ≤ n := by
    have h := Finset.le_sup (f := height) hi
    exact ⟨(le_max_left _ _).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h,
      ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩
  exact ⟨n, fit, colLen_rowSum_le centres lam fun i hi => (fit i hi).1,
    colLen_rowSum_le centres mu fun i hi => (fit i hi).2.1,
    colLen_rowSum_le centres nu fun i hi => (fit i hi).2.2⟩

/-- If the row sum has multiplicity one, every positive Littlewood–Richardson summand
has multiplicity one. -/
theorem local_coefficient_eq_one_of_rowSum [DecidableEq ι] (centres : Finset ι)
    (lam mu nu : ι → YoungDiagram)
    (localPositive : ∀ i ∈ centres, 0 < coefficient (lam i) (mu i) (nu i))
    (sumOne : coefficient (rowSum centres lam) (rowSum centres mu) (rowSum centres nu) = 1)
    {i : ι} (hi : i ∈ centres) : coefficient (lam i) (mu i) (nu i) = 1 := by
  obtain ⟨n, fit, hlam, hmu, hnu⟩ := compatibleRank_exists centres lam mu nu
  have count_eq (j : ι) (hj : j ∈ centres) :
      coefficient (lam j) (mu j) (nu j) = Hive.count (Hive.shapeBoundary n (lam j) (mu j) (nu j)) :=
    let ⟨hl, hm, hn⟩ := fit j hj
    coefficient_eq_hive_count hl hm hn
  have sumCount : Hive.count (∑ j ∈ centres, Hive.shapeBoundary n (lam j) (mu j) (nu j)) = 1 := by
    rw [← shapeBoundary_rowSum, ← coefficient_eq_hive_count hlam hmu hnu]
    exact sumOne
  rw [count_eq i hi]
  exact Hive.local_count_eq_one_of_count_sum_eq_one centres
    (fun j => Hive.shapeBoundary n (lam j) (mu j) (nu j))
    (fun j hj => count_eq j hj ▸ localPositive j hj) sumCount hi

/-- The row sum of `d` copies of a diagram is its horizontal stretch. -/
theorem rowSum_const_range_eq_stretch (d : ℕ) (diagram : YoungDiagram) :
    rowSum (Finset.range d) (fun _ => diagram) = stretch d diagram := by
  apply YoungDiagram.rowLen_injective
  funext r
  simp

/-- Stretching all diagrams multiplies every boundary entry by the stretch factor. -/
theorem shapeBoundary_stretch (n d : ℕ) (lam mu nu : YoungDiagram) :
    Hive.shapeBoundary n (stretch d lam) (stretch d mu) (stretch d nu) =
      d • Hive.shapeBoundary n lam mu nu := by
  ext r
  · change ((stretch d lam).rowLen r : ℤ) = d • (lam.rowLen r : ℤ)
    simp
  · change ((stretch d mu).rowLen r : ℤ) = d • (mu.rowLen r : ℤ)
    simp
  · change ((stretch d nu).rowLen r : ℤ) = d • (nu.rowLen r : ℤ)
    simp

/-- A positive coefficient larger than one cannot become one under a positive stretch. -/
theorem coefficient_eq_one_of_stretch {d : ℕ} {lam mu nu : YoungDiagram} (hd : 0 < d)
    (h : 0 < coefficient lam mu nu)
    (stretched : coefficient (stretch d lam) (stretch d mu) (stretch d nu) = 1) :
    coefficient lam mu nu = 1 := by
  have sumOne : coefficient (rowSum (Finset.range d) (fun _ => lam))
      (rowSum (Finset.range d) (fun _ => mu)) (rowSum (Finset.range d) (fun _ => nu)) = 1 := by
    simpa only [rowSum_const_range_eq_stretch] using stretched
  exact local_coefficient_eq_one_of_rowSum (Finset.range d) (fun _ => lam) (fun _ => mu)
    (fun _ => nu) (fun _ _ => h) sumOne (Finset.mem_range.mpr hd)

end QtSelection.LR
