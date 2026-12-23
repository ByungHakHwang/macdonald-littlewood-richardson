import QtSelection.LR.Horn.Spectra.OrbitNeighborhood

/-!
# A common Hermitian commutant gives a common block split

A nonzero traceless Hermitian matrix commuting with both summands has a nontrivial
eigenvalue block. Both summands and their sum preserve this block.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem eq_zero_of_commute_diagonal_of_ne {d : Fin n → ℝ} {A : Square n}
    (h : Commute (Matrix.diagonal fun i ↦ (d i : ℂ)) A)
    {i j : Fin n} (hij : d i ≠ d j) : A i j = 0 := by
  have hMul := congrFun (congrFun h.eq i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (A i j)] at hMul
  have hZero : ((d i : ℂ) - (d j : ℂ)) * A i j = 0 := by
    rw [sub_mul, hMul, sub_self]
  exact (mul_eq_zero.mp hZero).resolve_left
    (sub_ne_zero.mpr (fun he ↦ hij (Complex.ofReal_injective he)))

/-- A nonzero traceless Hermitian matrix in the common commutant gives a unitary frame
in which both summands and their sum have a common nonempty proper diagonal block. -/
theorem exists_common_unitary_block_of_traceless_commutant {A B : Square n}
    {T : tracelessHermitian n} (hT₀ : T ≠ 0) (hTA : Commute T.val A)
    (hTB : Commute T.val B) :
    ∃ (U : unitary (Square n)) (S : Finset (Fin n)),
      S.Nonempty ∧ S ≠ Finset.univ ∧
      ∀ i ∈ S, ∀ j ∉ S,
        (Unitary.conjStarAlgAut ℂ _ U A) i j = 0 ∧
        (Unitary.conjStarAlgAut ℂ _ U B) i j = 0 := by
  classical
  have hT := (mem_tracelessHermitian.mp T.property).1
  have hTrace := (mem_tracelessHermitian.mp T.property).2
  let t := hT.eigenvalues
  have ht₀ : t ≠ 0 := by
    intro ht
    exact hT₀ (Subtype.ext (hT.eigenvalues_eq_zero_iff.mp ht))
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ht₀
  let S := Finset.univ.filter fun i ↦ t i = t k
  have hS (i : Fin n) : i ∈ S ↔ t i = t k := by simp [S]
  have hSum : ∑ i, t i = 0 := by
    rw [trace_re_eq_sum_sortedSpectrum hT, sortedSpectrum_eq_comp] at hTrace
    exact (Equiv.sum_comp (spectrumIndex n) t).symm.trans hTrace
  have hProper : S ≠ Finset.univ := by
    intro he
    have ht : t = fun _ ↦ t k := by
      funext i
      exact (hS i).mp (he ▸ Finset.mem_univ i)
    have hSum' : ∑ _i : Fin n, t k = 0 := by
      rw [← hSum]
      exact Finset.sum_congr rfl fun i _ ↦ (congrFun ht i).symm
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum'
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt k.pos)
    exact hk ((mul_eq_zero.mp hSum').resolve_left hn)
  let U := star hT.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℂ _ U
  have hDiag : E T.val = Matrix.diagonal (Complex.ofReal ∘ t) :=
    hT.conjStarAlgAut_star_eigenvectorUnitary
  have hEA := hTA.map E
  have hEB := hTB.map E
  rw [hDiag] at hEA hEB
  refine ⟨U, S, ⟨k, (hS k).mpr rfl⟩, hProper, ?_⟩
  intro i hi j hj
  have hDiff : t i ≠ t j := fun he ↦ hj ((hS j).mpr (he.symm.trans ((hS i).mp hi)))
  exact ⟨eq_zero_of_commute_diagonal_of_ne hEA hDiff,
    eq_zero_of_commute_diagonal_of_ne hEB hDiff⟩

end QtSelection.LR.Horn
