import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Koszul boundary on the subset basis

Deleting an index multiplies by its coordinate equation with the usual
alternating sign. Deleting any two different indices in opposite orders
gives cancelling terms over every commutative coefficient ring.
-/

noncomputable section

namespace QtSelection.Geometry.Koszul

variable {ι R : Type*} [LinearOrder ι] [CommRing R]

/-- The position of an index in the increasing order on a finite subset. -/
def lowerCard (s : Finset ι) (i : ι) : ℕ := (s.filter (· < i)).card

/-- The coefficient for deletion at a coordinate with equation `a i`. -/
def deleteCoefficient (a : ι → R) (s : Finset ι) (i : ι) : R :=
  (-1) ^ lowerCard s i * a i

private theorem lowerCard_erase_of_lt {s : Finset ι} {i j : ι} (hi : i ∈ s) (hij : i < j) :
    lowerCard (s.erase i) j + 1 = lowerCard s j := by
  have hmem : i ∈ s.filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
  have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
  simp only [lowerCard, Finset.filter_erase, Finset.card_erase_of_mem hmem]
  omega

theorem lowerCard_erase_of_not_lt (s : Finset ι) {i j : ι} (hij : ¬ i < j) :
    lowerCard (s.erase i) j = lowerCard s j := by
  have hnot : i ∉ s.filter (· < j) := fun hi ↦ hij (Finset.mem_filter.mp hi).2
  simp only [lowerCard, Finset.filter_erase, Finset.erase_eq_of_notMem hnot]

private theorem deleteCoefficient_swap_of_lt (a : ι → R) {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hij : i < j) :
    deleteCoefficient a s i * deleteCoefficient a (s.erase i) j =
      -(deleteCoefficient a s j * deleteCoefficient a (s.erase j) i) := by
  simp only [deleteCoefficient, lowerCard_erase_of_not_lt s (not_lt_of_ge hij.le),
    ← lowerCard_erase_of_lt hi hij, pow_succ]
  ring

private theorem deleteCoefficient_swap (a : ι → R) {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    deleteCoefficient a s i * deleteCoefficient a (s.erase i) j =
      -(deleteCoefficient a s j * deleteCoefficient a (s.erase j) i) := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact deleteCoefficient_swap_of_lt a hi hij
  · rw [deleteCoefficient_swap_of_lt a hj hji, neg_neg]

/-- The Koszul boundary of a basis subset. -/
def basisBoundary (a : ι → R) (s : Finset ι) : Finset ι →₀ R :=
  ∑ i ∈ s, Finsupp.single (s.erase i) (deleteCoefficient a s i)

/-- The linear Koszul boundary in all degrees. -/
def boundary (a : ι → R) : (Finset ι →₀ R) →ₗ[R] (Finset ι →₀ R) :=
  Finsupp.linearCombination R (basisBoundary a)

@[simp]
theorem boundary_single (a : ι → R) (s : Finset ι) (r : R) :
    boundary a (Finsupp.single s r) = r • basisBoundary a s :=
  Finsupp.linearCombination_single R r s

private def doubleDeletion (a : ι → R) (s : Finset ι) (p : ι × ι) : Finset ι →₀ R :=
  Finsupp.single ((s.erase p.1).erase p.2)
    (deleteCoefficient a s p.1 * deleteCoefficient a (s.erase p.1) p.2)

private theorem doubleDeletion_add_swap (a : ι → R) {s : Finset ι} {p : ι × ι}
    (hp : p ∈ s.offDiag) : doubleDeletion a s p + doubleDeletion a s p.swap = 0 := by
  obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.mp hp
  have hSet : (s.erase p.1).erase p.2 = (s.erase p.2).erase p.1 := by
    ext i
    simp only [Finset.mem_erase]
    tauto
  simp only [doubleDeletion, Prod.fst_swap, Prod.snd_swap]
  rw [deleteCoefficient_swap a hi hj hne, hSet]
  simp

private theorem sum_doubleDeletion (a : ι → R) (s : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, doubleDeletion a s (i, j) =
      ∑ p ∈ s.offDiag, doubleDeletion a s p := by
  have hsets : s.offDiag = (s ×ˢ s).filter (fun p : ι × ι ↦ p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product, and_assoc]
  rw [hsets, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  have hErase : s.erase i = s.filter (i ≠ ·) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.2, Ne.symm h.1⟩, fun h ↦ ⟨Ne.symm h.2, h.1⟩⟩
  rw [hErase]

private theorem boundary_basisBoundary (a : ι → R) (s : Finset ι) :
    boundary a (basisBoundary a s) = 0 := by
  rw [basisBoundary, map_sum]
  simp_rw [boundary_single, basisBoundary, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  change (∑ i ∈ s, ∑ j ∈ s.erase i, doubleDeletion a s (i, j)) = 0
  rw [sum_doubleDeletion]
  refine Finset.sum_involution (fun p _ ↦ p.swap) (fun p hp ↦ doubleDeletion_add_swap a hp)
    (fun p hp _ ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ Prod.swap_swap p)
  · intro heq
    exact (Finset.mem_offDiag.mp hp).2.2 (congrArg Prod.snd heq)
  · obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_offDiag.mpr ⟨hj, hi, hne.symm⟩

/-- The Koszul boundary squares to zero. -/
theorem boundary_comp_boundary (a : ι → R) : (boundary a).comp (boundary a) = 0 := by
  apply Finsupp.lhom_ext
  intro s r
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, boundary_single, map_smul,
    boundary_basisBoundary, smul_zero]

end QtSelection.Geometry.Koszul
