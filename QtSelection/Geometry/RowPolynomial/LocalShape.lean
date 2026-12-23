import QtSelection.Geometry.RowPolynomial.TangentDivisibility
import QtSelection.Diagram
import PartitionDivision.TauCeti.Combinatorics.Young.OfRowLens

/-!
# Local diagrams of row polynomials

The orders of vanishing of the rows at a point form a Young diagram.
Row-product divisibility gives the corresponding inequality on these local
diagrams, and an equality of total row products gives the local size identity.
When the rows split, the local diagrams recover the original row degrees,
and the plane quotient is the product of the translated local quotients.
-/

noncomputable section

open Polynomial

namespace QtSelection.Geometry.RowPolynomials

variable {R : Type*} [CommRing R] [IsDomain R] {height : ℕ}

private theorem rootMultiplicity_antitone (D : RowPolynomials R height) (a : R) :
    Antitone (fun i : ℕ ↦ (D.polynomial i).rootMultiplicity a) := by
  intro i j hij
  exact rootMultiplicity_le_rootMultiplicity_of_dvd (D.monic i).ne_zero (D.dvd_of_le hij) a

/-- The local partition consists of the orders of the row polynomials at `a`. -/
def localShape (D : RowPolynomials R height) (a : R) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin height ↦ (D.polynomial i).rootMultiplicity a)
    (fun _ _ h ↦ D.rootMultiplicity_antitone a h)

@[simp] theorem rowLen_localShape (D : RowPolynomials R height) (a : R) (i : ℕ) :
    (D.localShape a).rowLen i = (D.polynomial i).rootMultiplicity a := by
  by_cases hi : i < height
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · have hi' := Nat.le_of_not_gt hi
    have hz : (D.localShape a).rowLen i = 0 :=
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi'
    rw [hz, D.tail_eq_one i hi']
    exact (rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])).symm

theorem colLen_localShape_le (D : RowPolynomials R height) (a : R) :
    (D.localShape a).colLen 0 ≤ height :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

theorem card_localShape (D : RowPolynomials R height) (a : R) :
    (D.localShape a).card = ∑ i ∈ Finset.range height, (D.localShape a).rowLen i :=
  YoungDiagram.card_eq_sum_range_rowLen _ (D.colLen_localShape_le a)

theorem rootMultiplicity_rowProduct (D : RowPolynomials R height) (a : R) (I : Finset ℕ) :
    (D.rowProduct I).rootMultiplicity a = ∑ i ∈ I, (D.localShape a).rowLen i := by
  classical
  rw [← count_roots, rowProduct, roots_prod _ _ (D.rowProduct_monic I).ne_zero,
    Multiset.count_bind]
  simp only [count_roots, rowLen_localShape, Finset.sum]

section Triple

variable {heightL heightM heightN : ℕ} {L : RowPolynomials R heightL}
    {M : RowPolynomials R heightM} {N : RowPolynomials R heightN}

/-- A row-product divisibility gives the corresponding Horn inequality at each centre. -/
theorem sum_localRowLengths_le_of_dvd {I J K : Finset ℕ}
    (h : L.rowProduct I * M.rowProduct J ∣ N.rowProduct K) (a : R) :
    (∑ i ∈ I, (L.localShape a).rowLen i) + (∑ j ∈ J, (M.localShape a).rowLen j) ≤
      ∑ k ∈ K, (N.localShape a).rowLen k := by
  have hh := rootMultiplicity_le_rootMultiplicity_of_dvd (N.rowProduct_monic K).ne_zero h a
  rw [rootMultiplicity_mul (mul_ne_zero (L.rowProduct_monic I).ne_zero (M.rowProduct_monic J).ne_zero),
    L.rootMultiplicity_rowProduct, M.rootMultiplicity_rowProduct, N.rootMultiplicity_rowProduct] at hh
  exact hh

/-- Equality of total row products gives the trace equality for every local triple. -/
theorem card_localShape_eq_of_total_rowProduct_eq
    (h : L.rowProduct (Finset.range heightL) * M.rowProduct (Finset.range heightM) =
      N.rowProduct (Finset.range heightN)) (a : R) :
    (L.localShape a).card + (M.localShape a).card = (N.localShape a).card := by
  have hh := congrArg (fun p : Polynomial R ↦ p.rootMultiplicity a) h
  rw [rootMultiplicity_mul (mul_ne_zero (L.rowProduct_monic _).ne_zero (M.rowProduct_monic _).ne_zero),
    L.rootMultiplicity_rowProduct, M.rootMultiplicity_rowProduct, N.rootMultiplicity_rowProduct,
    ← L.card_localShape, ← M.card_localShape, ← N.card_localShape] at hh
  exact hh

end Triple

/-- The finite set of centres of a row chart, read from its first row. -/
def centres (D : RowPolynomials R height) : Finset R := by
  classical
  exact (D.polynomial 0).roots.toFinset

@[simp] theorem mem_centres (D : RowPolynomials R height) (a : R) :
    a ∈ D.centres ↔ IsRoot (D.polynomial 0) a := by
  classical
  rw [centres, Multiset.mem_toFinset, mem_roots (D.monic 0).ne_zero]

theorem mem_centres_iff_card_localShape_pos (D : RowPolynomials R height) (a : R) :
    a ∈ D.centres ↔ 0 < (D.localShape a).card := by
  rw [D.mem_centres, ← rootMultiplicity_pos (D.monic 0).ne_zero, ← D.rowLen_localShape]
  constructor
  · exact fun h ↦ h.trans_le (QtSelection.rowLen_le_card _ 0)
  · intro h
    by_contra! h0
    have hz (i : ℕ) : (D.localShape a).rowLen i = 0 :=
      Nat.eq_zero_of_le_zero (((D.localShape a).rowLen_anti 0 i (Nat.zero_le i)).trans h0)
    rw [D.card_localShape, Finset.sum_eq_zero (fun i _ ↦ hz i)] at h
    exact (Nat.lt_irrefl 0) h

private theorem mem_centres_of_mem_row_roots (D : RowPolynomials R height) (i : ℕ)
    {a : R} (ha : a ∈ (D.polynomial i).roots) : a ∈ D.centres := by
  rw [D.mem_centres, ← rootMultiplicity_pos (D.monic 0).ne_zero]
  exact ((rootMultiplicity_pos (D.monic i).ne_zero).2 (isRoot_of_mem_roots ha)).trans_le
    (D.rootMultiplicity_antitone a (Nat.zero_le i))

/-- When the row polynomials split, each row degree is the sum of its local lengths. -/
theorem sum_localRowLengths_eq_natDegree (D : RowPolynomials R height)
    {s : Finset R} (hs : D.centres ⊆ s) (i : ℕ) (hi : (D.polynomial i).Splits) :
    (∑ a ∈ s, (D.localShape a).rowLen i) = (D.polynomial i).natDegree := by
  classical
  simp only [D.rowLen_localShape, ← count_roots (D.polynomial i)]
  rw [Multiset.sum_count_eq_card (fun _ h ↦ hs (D.mem_centres_of_mem_row_roots i h)),
    hi.natDegree_eq_card_roots]

/-- Summing local sizes over all centres recovers the length of the chart. -/
theorem sum_card_localShape_eq_length (D : RowPolynomials R height)
    {s : Finset R} (hs : D.centres ⊆ s) (hSplit : ∀ i, (D.polynomial i).Splits) :
    (∑ a ∈ s, (D.localShape a).card) = D.length := by
  simp only [D.card_localShape]
  rw [Finset.sum_comm, length,
    Fin.sum_univ_eq_sum_range (fun i ↦ (D.polynomial i).natDegree)]
  exact Finset.sum_congr rfl fun i _ ↦ D.sum_localRowLengths_eq_natDegree hs i (hSplit i)

/-- Factor a split row into the row polynomials of its translated local monomial charts. -/
theorem polynomial_eq_prod_localFactors (D : RowPolynomials R height) {s : Finset R}
    (hs : D.centres ⊆ s) (i : ℕ) (hi : (D.polynomial i).Splits) :
    D.polynomial i = ∏ a ∈ s, (X - C a) ^ (D.localShape a).rowLen i := by
  classical
  rw [hi.eq_prod_roots_of_monic (D.monic i), prod_multiset_root_eq_finset_root]
  simp only [D.rowLen_localShape]
  apply Finset.prod_subset
  · intro a ha
    exact hs (D.mem_centres_of_mem_row_roots i (Multiset.mem_toFinset.mp ha))
  · intro a _ ha
    have hz : (D.polynomial i).rootMultiplicity a = 0 := by
      rw [← count_roots]
      exact Multiset.count_eq_zero_of_notMem (fun h ↦ ha (Multiset.mem_toFinset.mpr h))
    rw [hz, pow_zero]

/-- A split chart supported at one centre is a translate of a monomial chart, row by row. -/
theorem polynomial_eq_pow_of_centres_subset_singleton (D : RowPolynomials R height) (a : R)
    (hs : D.centres ⊆ {a}) (i : ℕ) (hi : (D.polynomial i).Splits) :
    D.polynomial i = (X - C a) ^ (D.polynomial i).natDegree := by
  have hdegree : (D.localShape a).rowLen i = (D.polynomial i).natDegree := by
    simpa only [Finset.sum_singleton] using D.sum_localRowLengths_eq_natDegree hs i hi
  simpa only [Finset.prod_singleton, hdegree] using D.polynomial_eq_prod_localFactors hs i hi

section Triple

variable {heightL heightM heightN : ℕ} {L : RowPolynomials R heightL}
    {M : RowPolynomials R heightM} {N : RowPolynomials R heightN}

/-- The centres occurring in any factor of the triple. -/
def tripleCentres (L : RowPolynomials R heightL) (M : RowPolynomials R heightM)
    (N : RowPolynomials R heightN) : Finset R := by
  classical
  exact L.centres ∪ M.centres ∪ N.centres

@[simp] theorem mem_tripleCentres (a : R) :
    a ∈ tripleCentres L M N ↔ a ∈ L.centres ∨ a ∈ M.centres ∨ a ∈ N.centres := by
  classical
  simp [tripleCentres]

/-- Equality of total row products says that the output has positive local length at
every centre of any of the three charts. -/
theorem card_localShape_pos_of_mem_triple_centres
    (h : L.rowProduct (Finset.range heightL) * M.rowProduct (Finset.range heightM) =
      N.rowProduct (Finset.range heightN)) {a : R}
    (ha : a ∈ tripleCentres L M N) : 0 < (N.localShape a).card := by
  simp only [mem_tripleCentres, mem_centres_iff_card_localShape_pos] at ha
  have hn := card_localShape_eq_of_total_rowProduct_eq h a
  rcases ha with hL | hM | hN <;> omega

/-- At two or more centres, every local output has smaller length than the entire output. -/
theorem card_localShape_lt_length_of_one_lt_card_tripleCentres
    (h : L.rowProduct (Finset.range heightL) * M.rowProduct (Finset.range heightM) =
      N.rowProduct (Finset.range heightN)) (hSplit : ∀ i, (N.polynomial i).Splits)
    (hTwo : 1 < (tripleCentres L M N).card) {a : R} (ha : a ∈ tripleCentres L M N) :
    (N.localShape a).card < N.length := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne hTwo a
  rw [← N.sum_card_localShape_eq_length (s := tripleCentres L M N)
    (fun z hz ↦ (mem_tripleCentres z).2 (Or.inr (Or.inr hz))) hSplit]
  exact Finset.single_lt_sum (f := fun z ↦ (N.localShape z).card) hba ha hb
    (card_localShape_pos_of_mem_triple_centres h hb) (fun _ _ _ ↦ Nat.zero_le _)

end Triple

section LocalDecomposition

variable {F : Type*} [Field F] {height : ℕ}

/-- The row chart for the translated monomial scheme of one centre. -/
def translatedLocal (D : RowPolynomials F height) (a : F) : RowPolynomials F height where
  polynomial i := (X - C a) ^ (D.localShape a).rowLen i
  monic i := (monic_X_sub_C a).pow _
  adjacent_dvd i := pow_dvd_pow _ ((D.localShape a).rowLen_anti i (i + 1) (Nat.le_succ i))
  tail_eq_one i hi := by
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le ((D.colLen_localShape_le a).trans hi), pow_zero]

/-- For split rows, the plane ideal is the intersection of its translated local plane ideals. -/
theorem planeIdeal_eq_iInf_translatedLocal (D : RowPolynomials F height) {s : Finset F}
    (hs : D.centres ⊆ s) (hSplit : ∀ i, (D.polynomial i).Splits) :
    D.planeIdeal = ⨅ a : s, (D.translatedLocal a.val).planeIdeal := by
  ext p
  rw [Ideal.mem_iInf]
  change (∀ i, D.polynomial i ∣ (planeEquiv F p).coeff i) ↔
    ∀ a : s, ∀ i, (X - C a.val) ^ (D.localShape a.val).rowLen i ∣ (planeEquiv F p).coeff i
  constructor
  · intro h a i
    have hi := h i
    rw [D.polynomial_eq_prod_localFactors hs i (hSplit i)] at hi
    exact (Finset.dvd_prod_of_mem (fun b ↦ (X - C b) ^ (D.localShape b).rowLen i) a.prop).trans hi
  · intro h i
    rw [D.polynomial_eq_prod_localFactors hs i (hSplit i)]
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact (pairwise_coprime_X_sub_C (s := id) Function.injective_id hab).pow
    · exact fun a ha ↦ h ⟨a, ha⟩ i

end LocalDecomposition

end QtSelection.Geometry.RowPolynomials
