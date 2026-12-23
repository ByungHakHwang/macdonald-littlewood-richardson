import QtSelection.LR.Horn.Spectra

/-!
# Extracting a Hermitian block spectrum

When a principal block has zero entries across its rows on the
complementary columns, its characteristic roots are a submultiset of
those of the ambient matrix. This selects actual sorted-spectrum indices
with the correct multiplicities, including repeated eigenvalues.
-/

noncomputable section

namespace QtSelection.LR.Horn

private theorem exists_map_eq_of_le_map {α β : Type*} (f : α → β)
    {s : Multiset α} {m : Multiset β} (h : m ≤ s.map f) :
    ∃ t : Multiset α, t ≤ s ∧ t.map f = m := by
  induction m using Multiset.induction_on generalizing s with
  | empty =>
    exact ⟨0, Multiset.zero_le _, Multiset.map_zero _⟩
  | cons b m ih =>
    have hb : b ∈ s.map f := Multiset.mem_of_le h (Multiset.mem_cons_self _ _)
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem ha
    have hm : m ≤ s'.map f := by simpa only [Multiset.map_cons, Multiset.cons_le_cons_iff] using h
    obtain ⟨t, ht, he⟩ := ih hm
    exact ⟨a ::ₘ t, Multiset.cons_le_cons _ ht, by rw [Multiset.map_cons, he]⟩

/-- A submultiset of the readings on a finite index set is the multiset
of readings on some subset of the same index set. -/
theorem exists_subset_with_valueMultiset {α β : Type*} (S : Finset α) (f : α → β)
    (m : Multiset β) (h : m ≤ S.val.map f) :
    ∃ T : Finset α, T ⊆ S ∧ T.val.map f = m := by
  obtain ⟨t, ht, he⟩ := exists_map_eq_of_le_map f h
  exact ⟨⟨t, Multiset.nodup_of_le ht S.nodup⟩, fun _ hi ↦ Multiset.mem_of_le ht hi, he⟩

/-- One vanishing off-diagonal block gives a factorization of the
characteristic polynomial into the two principal blocks. -/
theorem charpoly_eq_mul_principal_block_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (S : Finset ι)
    (hCross : ∀ i ∈ S, ∀ j ∉ S, A i j = 0) :
    A.charpoly = (A.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)).charpoly *
      (A.submatrix (fun j : {i : ι // i ∉ S} ↦ j.val) (fun j : {i : ι // i ∉ S} ↦ j.val)).charpoly := by
  let T := {i : ι // i ∉ S}
  let e : S ⊕ T ≃ ι := Equiv.sumCompl fun i ↦ i ∈ S
  let L := A.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)
  let M := A.submatrix (fun i : T ↦ i.val) (fun i : S ↦ i.val)
  let R := A.submatrix (fun i : T ↦ i.val) (fun i : T ↦ i.val)
  have hBlock : Matrix.reindex e.symm e.symm A = Matrix.fromBlocks L 0 M R := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact hCross i.val i.property j.val j.property
    | inr i => cases j <;> rfl
  calc
    _ = (Matrix.reindex e.symm e.symm A).charpoly := (Matrix.charpoly_reindex e.symm A).symm
    _ = _ := by rw [hBlock, Matrix.charpoly_fromBlocks_zero₁₂]

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

/-- The characteristic roots of a Hermitian matrix, including
multiplicities, are its decreasing eigenvalue list. -/
theorem roots_charpoly_eq_sortedSpectrum (hA : A.IsHermitian) :
    A.charpoly.roots = (Finset.univ : Finset (Fin n)).val.map (fun i ↦ (sortedSpectrum hA i : ℂ)) := by
  rw [hA.roots_charpoly_eq_eigenvalues, sortedSpectrum_eq_comp]
  change Multiset.map (Complex.ofReal ∘ hA.eigenvalues) _ =
    Multiset.map ((Complex.ofReal ∘ hA.eigenvalues) ∘ spectrumIndex n) _
  rw [← Multiset.map_map (Complex.ofReal ∘ hA.eigenvalues) (spectrumIndex n),
    Multiset.map_univ_val_equiv]

/-- The spectrum of a principal block selects a subset of the ambient
sorted eigenvalue indices with its full multiplicities. -/
theorem exists_sortedSpectrum_indices_principal_block (hA : A.IsHermitian) (S : Finset (Fin n))
    (hCross : ∀ i ∈ S, ∀ j ∉ S, A i j = 0) :
    ∃ I : Finset (Fin n), I.card = S.card ∧
      I.val.map (sortedSpectrum hA) =
        (Finset.univ : Finset S).val.map (hA.submatrix (fun i : S ↦ i.val)).eigenvalues := by
  let L := A.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)
  let R := A.submatrix (fun j : {i : Fin n // i ∉ S} ↦ j.val) (fun j : {i : Fin n // i ∉ S} ↦ j.val)
  have hPoly : A.charpoly = L.charpoly * R.charpoly := charpoly_eq_mul_principal_block_charpoly A S hCross
  have hRoots := Polynomial.roots_mul (mul_ne_zero L.charpoly_monic.ne_zero R.charpoly_monic.ne_zero)
  have hLe : L.charpoly.roots ≤ A.charpoly.roots := by
    rw [hPoly, hRoots]
    exact Multiset.le_add_right _ _
  rw [roots_charpoly_eq_sortedSpectrum hA] at hLe
  obtain ⟨I, _, hI⟩ := exists_subset_with_valueMultiset Finset.univ _ L.charpoly.roots hLe
  have hL : L.IsHermitian := hA.submatrix _
  have he := congrArg (Multiset.map Complex.re) (hI.trans hL.roots_charpoly_eq_eigenvalues)
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at he
  have hCard := congrArg Multiset.card he
  simp only [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_coe] at hCard
  exact ⟨I, hCard, he⟩

/-- The real trace of a principal block is the sum over the corresponding
indices of the ambient sorted spectrum. -/
theorem exists_sum_sortedSpectrum_eq_trace_principal_block (hA : A.IsHermitian) (S : Finset (Fin n))
    (hCross : ∀ i ∈ S, ∀ j ∉ S, A i j = 0) :
    ∃ I : Finset (Fin n), I.card = S.card ∧
      (∑ i ∈ I, sortedSpectrum hA i) =
        (A.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val)).trace.re := by
  obtain ⟨I, hCard, hSpec⟩ := exists_sortedSpectrum_indices_principal_block hA S hCross
  refine ⟨I, hCard, ?_⟩
  rw [(hA.submatrix (fun i : S ↦ i.val)).trace_eq_sum_eigenvalues, Complex.re_sum]
  exact congrArg Multiset.sum hSpec


/-- A common principal block yields equal-cardinality spectral
subsets whose sums obey the trace identity on that block. -/
theorem exists_equal_card_index_sums_of_common_block {B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S : Finset (Fin n))
    (hCrossA : ∀ i ∈ S, ∀ j ∉ S, A i j = 0)
    (hCrossB : ∀ i ∈ S, ∀ j ∉ S, B i j = 0) :
    ∃ I J K : Finset (Fin n), I.card = S.card ∧ J.card = S.card ∧ K.card = S.card ∧
      (∑ k ∈ K, sortedSpectrum (hA.add hB) k) =
        (∑ i ∈ I, sortedSpectrum hA i) + (∑ j ∈ J, sortedSpectrum hB j) := by
  obtain ⟨I, hI, hTraceA⟩ := exists_sum_sortedSpectrum_eq_trace_principal_block hA S hCrossA
  obtain ⟨J, hJ, hTraceB⟩ := exists_sum_sortedSpectrum_eq_trace_principal_block hB S hCrossB
  have hCrossC : ∀ i ∈ S, ∀ j ∉ S, (A + B) i j = 0 := by
    intro i hi j hj
    simp [hCrossA i hi j hj, hCrossB i hi j hj]
  obtain ⟨K, hK, hTraceC⟩ := exists_sum_sortedSpectrum_eq_trace_principal_block
    (hA.add hB) S hCrossC
  refine ⟨I, J, K, hI, hJ, hK, ?_⟩
  rw [hTraceA, hTraceB, hTraceC]
  have hAdd : (A + B).submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val) =
      A.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val) +
        B.submatrix (fun i : S ↦ i.val) (fun i : S ↦ i.val) := rfl
  rw [hAdd, Matrix.trace_add, Complex.add_re]

end QtSelection.LR.Horn
