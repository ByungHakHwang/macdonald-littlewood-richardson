import QtSelection.LR.Horn.Spectra.BlockSpectrum

/-!
# Ranks and partial spectra of common principal blocks

When the full sum has maximal rank and the two summand ranks add to that rank,
their restrictions to a common principal block have ranks adding to its size.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}

private theorem hermitian_rank_eq_card_nonzero_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.rank = (A.charpoly.roots.filter (· ≠ 0)).card := by
  classical
  rw [hA.rank_eq_card_non_zero_eigs, hA.roots_charpoly_eq_eigenvalues,
    Multiset.filter_map, Multiset.card_map]
  rw [Fintype.card_subtype]
  change _ = (Multiset.filter (fun i ↦ Complex.ofReal (hA.eigenvalues i) ≠ 0)
    (Finset.univ : Finset ι).val).card
  simp only [Complex.ofReal_ne_zero]
  rfl

/-- The rank of a complex matrix sum is at most the sum of the ranks. -/
theorem matrix_rank_add_le {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The two principal blocks in a Hermitian block decomposition account for the
full rank, including the case of a zero or empty block. -/
theorem rank_eq_rank_principal_blocks (hA : A.IsHermitian) (S : Finset (Fin n))
    (hCross : ∀ i ∈ S, ∀ j ∉ S, A i j = 0) :
    A.rank = (A.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)).rank +
      (A.submatrix (fun i : {j // j ∉ S} ↦ i.val) (fun i : {j // j ∉ S} ↦ i.val)).rank := by
  classical
  let L := A.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)
  let R := A.submatrix (fun i : {j // j ∉ S} ↦ i.val) (fun i : {j // j ∉ S} ↦ i.val)
  have hL : L.IsHermitian := hA.submatrix _
  have hR : R.IsHermitian := hA.submatrix _
  change A.rank = L.rank + R.rank
  rw [hermitian_rank_eq_card_nonzero_roots hA, hermitian_rank_eq_card_nonzero_roots hL,
    hermitian_rank_eq_card_nonzero_roots hR, charpoly_eq_mul_principal_block_charpoly A S hCross]
  change ((L.charpoly * R.charpoly).roots.filter (· ≠ 0)).card = _
  rw [Polynomial.roots_mul (mul_ne_zero L.charpoly_monic.ne_zero R.charpoly_monic.ne_zero),
    Multiset.filter_add, Multiset.card_add]

/-- A full-rank Hermitian sum with complementary summand ranks keeps those ranks
complementary on each common block. -/
theorem rank_add_eq_for_principal_block_of_full_rank_sum (hA : A.IsHermitian) (hB : B.IsHermitian)
    (S : Finset (Fin n)) (hCrossA : ∀ i ∈ S, ∀ j ∉ S, A i j = 0)
    (hCrossB : ∀ i ∈ S, ∀ j ∉ S, B i j = 0)
    (hFull : (A + B).rank = n) (hTotal : A.rank + B.rank = n) :
    (A.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)).rank +
      (B.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)).rank = S.card := by
  classical
  let L (M : Matrix (Fin n) (Fin n) ℂ) :=
    M.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)
  let R (M : Matrix (Fin n) (Fin n) ℂ) :=
    M.submatrix (fun i : {j // j ∉ S} ↦ i.val) (fun i : {j // j ∉ S} ↦ i.val)
  have hCrossC : ∀ i ∈ S, ∀ j ∉ S, (A + B) i j = 0 := by
    intro i hi j hj
    simp [hCrossA i hi j hj, hCrossB i hi j hj]
  have hSA : A.rank = (L A).rank + (R A).rank := rank_eq_rank_principal_blocks hA S hCrossA
  have hSB : B.rank = (L B).rank + (R B).rank := rank_eq_rank_principal_blocks hB S hCrossB
  have hSC : (A + B).rank = (L (A + B)).rank + (R (A + B)).rank :=
    rank_eq_rank_principal_blocks (hA.add hB) S hCrossC
  have hLSize : (L (A + B)).rank ≤ S.card := by
    simpa only [Fintype.card_coe] using (L (A + B)).rank_le_card_width
  have hRSize : (R (A + B)).rank ≤ n - S.card := by
    have hCard : Fintype.card {j : Fin n // j ∉ S} = n - S.card := by
      rw [Fintype.card_subtype_compl (fun j : Fin n ↦ j ∈ S), Fintype.card_fin, Fintype.card_coe]
    exact (R (A + B)).rank_le_card_width.trans_eq hCard
  have hLAdd : (L (A + B)).rank ≤ (L A).rank + (L B).rank := matrix_rank_add_le (L A) (L B)
  have hRAdd : (R (A + B)).rank ≤ (R A).rank + (R B).rank := matrix_rank_add_le (R A) (R B)
  have hSSize : S.card ≤ n := by simpa only [Fintype.card_fin] using S.card_le_univ
  change (L A).rank + (L B).rank = S.card
  omega

/-- Discarding zero eigenvalues from a principal block selects exactly as many
ambient indices as the rank of the block and preserves its real trace. -/
theorem exists_nonzero_rank_indices_principal_block (hA : A.IsHermitian) (S : Finset (Fin n))
    (hCross : ∀ i ∈ S, ∀ j ∉ S, A i j = 0) :
    ∃ I : Finset (Fin n),
      I.card = (A.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)).rank ∧
      (∀ i ∈ I, sortedSpectrum hA i ≠ 0) ∧
      (∑ i ∈ I, sortedSpectrum hA i) =
        (A.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)).trace.re := by
  classical
  obtain ⟨I, _, hMult⟩ := exists_sortedSpectrum_indices_principal_block hA S hCross
  let L := A.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)
  have hL : L.IsHermitian := hA.submatrix _
  let I' := I.filter fun i ↦ sortedSpectrum hA i ≠ 0
  refine ⟨I', ?_, fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
  · have hCount := congrArg (fun s : Multiset ℝ ↦ (s.filter (· ≠ 0)).card) hMult
    simp only [Multiset.filter_map, Multiset.card_map, Function.comp_apply,
      ← Finset.filter_val, ← Finset.card_def] at hCount
    rw [hL.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    exact hCount
  · change (∑ i ∈ I', sortedSpectrum hA i) = L.trace.re
    have hSum : (∑ i ∈ I, sortedSpectrum hA i) = L.trace.re := by
      rw [hL.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact congrArg Multiset.sum hMult
    rw [← hSum]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hNot
    by_contra hi₀
    exact hNot (Finset.mem_filter.mpr ⟨hi, hi₀⟩)

end QtSelection.LR.Horn
