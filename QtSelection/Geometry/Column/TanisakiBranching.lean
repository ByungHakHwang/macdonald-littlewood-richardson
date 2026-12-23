import QtSelection.Geometry.Column.TanisakiFinite
import PartitionDivision.TauCeti.Combinatorics.Young.Corner

/-!
# Relations for a distinguished Tanisaki variable

The elementary symmetric functions on a subset and on that subset with
one more label satisfy the usual one-variable recursion. In the Tanisaki
quotient it converts consecutive vanishing relations into multiplication
by a power of the distinguished coordinate.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MvPolynomial

private theorem esymm_cons_succ {A : Type*} [CommSemiring A] (z : A)
    (s : Multiset A) (r : ℕ) :
    (z ::ₘ s).esymm (r + 1) = s.esymm (r + 1) + z * s.esymm r := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map]
  simp only [Function.comp_apply, Multiset.prod_cons, Multiset.sum_map_mul_left, Multiset.esymm]

theorem pow_mul_esymm_of_insert_vanishing {A ι : Type*} [CommRing A] [DecidableEq ι]
    (z : ι → A) {i : ι} {s : Finset ι} (hi : i ∉ s) (r m : ℕ)
    (h : ∀ t : ℕ, 0 < t → t ≤ m → ((insert i s).val.map z).esymm (r + t) = 0) :
    (-z i) ^ m * (s.val.map z).esymm r = (s.val.map z).esymm (r + m) := by
  have hval : (insert i s).val.map z = z i ::ₘ s.val.map z := by
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem hi, Multiset.map_cons]
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := h (m + 1) (Nat.succ_pos _) le_rfl
    rw [hval, ← Nat.add_assoc, esymm_cons_succ] at hstep
    rw [pow_succ', mul_assoc, ih (fun t ht htm ↦ h t ht (Nat.le_succ_of_le htm)), neg_mul]
    simpa only [Nat.add_assoc] using neg_eq_of_add_eq_zero_left hstep

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "Labels" => OrderedLabel μ.card
local notation "Q" => tanisakiQuotient K μ

/-- The image of a labelled variable in the Tanisaki quotient. -/
def tanisakiCoordinate (i : Labels) : Q :=
  Ideal.Quotient.mk (tanisakiIdeal K μ) (X i)

theorem tanisakiQuotient_mk_generator (s : Finset Labels) (r : ℕ) :
    Ideal.Quotient.mk (tanisakiIdeal K μ) (tanisakiGenerator K μ s r) =
      (s.val.map (tanisakiCoordinate K μ)).esymm r := by
  let f := Ideal.Quotient.mkₐ K (tanisakiIdeal K μ)
  have hf : f = aeval (tanisakiCoordinate K μ) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  change f (tanisakiGenerator K μ s r) = _
  rw [hf, tanisakiGenerator, aeval_rename, aeval_esymm_eq_multiset_esymm,
    Finset.univ_eq_attach, Finset.attach_val]
  exact congrArg (fun m ↦ m.esymm r) (Multiset.attach_map_val' s.val (tanisakiCoordinate K μ))

theorem tanisakiCoordinate_esymm_eq_zero (s : Finset Labels) {r : ℕ}
    (hr : tanisakiThreshold μ s < r) : (s.val.map (tanisakiCoordinate K μ)).esymm r = 0 := by
  by_cases hcard : r ≤ s.card
  · rw [← tanisakiQuotient_mk_generator]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨s, r, hcard, hr, rfl⟩
  · apply Multiset.esymm_of_card_lt
    rw [Multiset.card_map]
    exact Nat.lt_of_not_ge hcard

private theorem diagram_width_le_card : μ.rowLen 0 ≤ μ.card := by
  rw [YoungDiagram.rowLen_eq_card, YoungDiagram.card, YoungDiagram.row]
  exact Finset.card_filter_le _ _

/-- The threshold equals the number of cells in the first complementary
columns, minus the number of those columns. -/
theorem tanisakiThreshold_eq_prefix (s : Finset (OrderedLabel.{u} μ.card)) :
    tanisakiThreshold μ s =
      (∑ j ∈ Finset.range (μ.card - s.card), μ.colLen j) - (μ.card - s.card) := by
  let m := μ.card - s.card
  have hcard : s.card ≤ μ.card := by
    simpa only [Fintype.card_ulift, Fintype.card_fin] using Finset.card_le_univ s
  have hcol (j : ℕ) (hj : μ.rowLen 0 ≤ j) : μ.colLen j = 0 := by
    by_contra hz
    have hmem : (0, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hz)
    exact (Nat.not_lt_of_ge hj) (YoungDiagram.mem_iff_lt_rowLen.mp hmem)
  have htail : (∑ j ∈ Finset.Ico m (μ.rowLen 0), μ.colLen j) =
      ∑ j ∈ Finset.Ico m μ.card, μ.colLen j := by
    apply Finset.sum_subset
    · intro j hj
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
        (Finset.mem_Ico.mp hj).2.trans_le (diagram_width_le_card μ)⟩
    · intro j hj hn
      exact hcol j (Nat.le_of_not_gt fun h ↦ hn (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, h⟩))
  have htotal := YoungDiagram.card_eq_sum_range_rowLen μ.transpose
    (N := μ.card) (by rw [YoungDiagram.colLen_transpose]; exact diagram_width_le_card μ)
  rw [YoungDiagram.card_transpose, funext (YoungDiagram.rowLen_transpose μ)] at htotal
  have hsplit : (∑ j ∈ Finset.range m, μ.colLen j) +
      (∑ j ∈ Finset.Ico m μ.card, μ.colLen j) = μ.card := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le _) (Nat.sub_le _ _),
      ← Finset.range_eq_Ico, ← htotal]
  change s.card - (∑ j ∈ Finset.Ico m (μ.rowLen 0), μ.colLen j) = _
  rw [htail]
  dsimp only [m] at hsplit ⊢
  omega

/-- The height of the diagram is a nilpotence bound for each coordinate. -/
theorem tanisakiCoordinate_pow_height_eq_zero (i : Labels) :
    tanisakiCoordinate K μ i ^ μ.colLen 0 = 0 := by
  classical
  let s : Finset Labels := Finset.univ.erase i
  have hn : 0 < μ.card := Nat.zero_lt_of_lt i.down.isLt
  have hcard : μ.card - s.card = 1 := by
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_ulift, Fintype.card_fin]
    omega
  have hh : 0 < μ.colLen 0 := by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < μ.cells.card from hn)
    have hmem : c.1 < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
    exact (Nat.zero_lt_of_lt hmem).trans_le (μ.colLen_anti 0 c.2 c.2.zero_le)
  have ht : tanisakiThreshold μ s < μ.colLen 0 := by
    rw [tanisakiThreshold_eq_prefix, hcard, Finset.range_one, Finset.sum_singleton]
    omega
  have hrec := pow_mul_esymm_of_insert_vanishing (tanisakiCoordinate K μ)
    (i := i) (s := s) (by simp [s]) 0 (μ.colLen 0) (fun t ht _ ↦ by
      rw [show insert i s = Finset.univ from Finset.insert_erase (Finset.mem_univ i), Nat.zero_add]
      apply tanisakiCoordinate_esymm_eq_zero K μ
      simpa only [tanisakiThreshold_univ] using ht)
  rw [Multiset.esymm_zero, mul_one, Nat.zero_add, tanisakiCoordinate_esymm_eq_zero K μ s ht] at hrec
  have h := congrArg (fun x : Q ↦ (-1) ^ μ.colLen 0 * x) hrec
  change (-1 : Q) ^ μ.colLen 0 * (-tanisakiCoordinate K μ i) ^ μ.colLen 0 =
    (-1 : Q) ^ μ.colLen 0 * 0 at h
  have he : (-1 : Q) * (-tanisakiCoordinate K μ i) = tanisakiCoordinate K μ i := by ring
  rw [← mul_pow, he, mul_zero] at h
  exact h

end QtSelection.Geometry.Column
