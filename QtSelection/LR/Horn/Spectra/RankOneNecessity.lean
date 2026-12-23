import QtSelection.LR.Horn.Interlacing
import QtSelection.LR.Horn.Spectra.Weyl

/-!
# The spectral interlacing inequalities

Positive semidefinite summands increase every eigenvalue. Intersecting
spectral subspaces with the perturbation kernel bounds the eigenvalue at
a shifted index. A block of length one gives rank-one interlacing.
-/

noncomputable section

open scoped ComplexOrder

namespace QtSelection.LR.Horn

/-- A Hermitian spectrum padded from a list of length k has rank at most k. -/
theorem rank_le_of_sortedSpectrum_eq_pad {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {α : Fin k → ℝ}
    (hPad : sortedSpectrum hA = padSpectrum α) : A.rank ≤ k := by
  classical
  rw [hA.rank_eq_card_non_zero_eigs, ← Fintype.card_fin k]
  let index (i : {i // hA.eigenvalues i ≠ 0}) : Fin n := (spectrumIndex n).symm i.val
  have hBound (i : {i // hA.eigenvalues i ≠ 0}) : (index i).val < k := by
    have hEq := congrFun hPad (index i)
    rw [sortedSpectrum_eq_comp, Function.comp_apply] at hEq
    change hA.eigenvalues ((spectrumIndex n) ((spectrumIndex n).symm i.val)) = _ at hEq
    rw [Equiv.apply_symm_apply] at hEq
    by_contra hi
    rw [padSpectrum, dite_eq_right hi] at hEq
    exact i.property hEq
  apply Fintype.card_le_of_injective (fun i ↦ (⟨(index i).val, hBound i⟩ : Fin k))
  intro i j he
  apply Subtype.ext
  have hValues : (index i).val = (index j).val := congrArg (fun j : Fin k ↦ j.val) he
  exact (spectrumIndex n).symm.injective (Fin.ext hValues)

/-- The rank and kernel dimension sum to the ambient dimension in
Euclidean matrix coordinates. -/
theorem rank_add_finrank_ker_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.rank + Module.finrank ℂ (LinearMap.ker A.toEuclideanLin) = n := by
  have hDim := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.rank_eq_finrank_range_toLin, finrank_euclideanSpace_fin] at hDim
  exact hDim

/-- Every decreasing eigenvalue increases under a positive semidefinite
perturbation, by lower Weyl with its smallest eigenvalue. -/
theorem sortedSpectrum_le_sortedSpectrum_add_of_posSemidef {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef) (i : Fin n) :
    sortedSpectrum hA i ≤ sortedSpectrum (hA.add hB.isHermitian) i := by
  have hi := i.isLt
  let last : Fin n := ⟨n - 1, by omega⟩
  have hSpec : HermitianSpectra (sortedSpectrum hA) (sortedSpectrum hB.isHermitian)
      (sortedSpectrum (hA.add hB.isHermitian)) := ⟨A, B, hA, hB.isHermitian, rfl, rfl, rfl⟩
  have hNonneg := (posSemidef_iff_sortedSpectrum_nonneg hB.isHermitian).mp hB last
  apply (le_add_of_nonneg_right hNonneg).trans
  apply hermitianSpectra_weyl_lower hSpec i last i
  change n + i.val ≤ i.val + (n - 1) + 1
  omega

/-- A perturbation of rank at most k can shift a decreasing eigenvalue
list by at most k indices. The comparison vector lies in its kernel. -/
theorem sortedSpectrum_add_shift_le_of_rank_le {n k : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hRank : B.rank ≤ k) (i j : Fin n) (hij : i.val + k ≤ j.val) :
    sortedSpectrum (hA.add hB) j ≤ sortedSpectrum hA i := by
  let hC := hA.add hB
  let S := spectralSubspace hC (Finset.Iic j)
  let T := spectralSubspace hA (Finset.Ici i)
  let K := LinearMap.ker B.toEuclideanLin
  have hS : Module.finrank ℂ S = j.val + 1 := by
    dsimp only [S]
    rw [finrank_spectralSubspace, Fin.card_Iic]
  have hT : Module.finrank ℂ T = n - i.val := by
    dsimp only [T]
    rw [finrank_spectralSubspace, Fin.card_Ici]
  have hK : B.rank + Module.finrank ℂ K = n := rank_add_finrank_ker_toEuclideanLin B
  have hST := finrank_inf_add_ge S T
  obtain ⟨x, hx0, hx⟩ := exists_nonzero_mem_inf_of_finrank_lt_sum (S ⊓ T) K (by
    rw [hS, hT] at hST
    omega)
  obtain ⟨hxST, hxK⟩ := Submodule.mem_inf.mp hx
  obtain ⟨hxS, hxT⟩ := Submodule.mem_inf.mp hxST
  have hLo := le_quadForm_on_spectralSubspace hC hxS (c := sortedSpectrum hC j)
    (fun a ha ↦ sortedSpectrum_antitone hC (Finset.mem_Iic.mp ha))
  have hHi := quadForm_le_on_spectralSubspace hA hxT (c := sortedSpectrum hA i)
    (fun a ha ↦ sortedSpectrum_antitone hA (Finset.mem_Ici.mp ha))
  have hZero : quadForm B x = 0 := by
    have hxZero : B.toEuclideanLin x = 0 := LinearMap.mem_ker.mp hxK
    simp [quadForm, hxZero]
  have hForms : quadForm (A + B) x = quadForm A x := by rw [quadForm_add, hZero, add_zero]
  rw [hForms] at hLo
  have hNorm : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
  exact le_of_mul_le_mul_right (hLo.trans hHi) hNorm

/-- The four interlacing bounds are necessary for every two-block
positive semidefinite realization. -/
theorem ressayreInterlacing_of_twoBlockSpectra {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}
    (h : TwoBlockSpectra α β γ) : RessayreInterlacing α β γ := by
  obtain ⟨A, B, hA, hB, hα, hβ, hγ⟩ := h
  have hγ' : sortedSpectrum (hB.add hA).isHermitian = γ :=
    (sortedSpectrum_congr (add_comm B A) _ _).trans hγ
  have hRankA := rank_le_of_sortedSpectrum_eq_pad hA.isHermitian hα
  have hRankB := rank_le_of_sortedSpectrum_eq_pad hB.isHermitian hβ
  constructor
  · intro i
    let a : Fin (r₁ + r₂) := Fin.castAdd r₂ i
    have hRead : padSpectrum α a = α i := padSpectrum_castAdd α r₂ i
    have hLo := sortedSpectrum_add_shift_le_of_rank_le hA.isHermitian hB.isHermitian
      hRankB a (i.addNat r₂) le_rfl
    have hHi := sortedSpectrum_le_sortedSpectrum_add_of_posSemidef hA.isHermitian hB a
    exact ⟨by simpa only [hγ, hα, hRead] using hLo, by simpa only [hγ, hα, hRead] using hHi⟩
  · intro j
    let b : Fin (r₁ + r₂) := Fin.castLE (Nat.le_add_left r₂ r₁) j
    have hRead : padSpectrum β b = β j := by simp [padSpectrum, b, j.isLt]
    have hShift : b.val + r₁ ≤ (Fin.natAdd r₁ j).val := by
      change j.val + r₁ ≤ r₁ + j.val
      omega
    have hLo := sortedSpectrum_add_shift_le_of_rank_le hB.isHermitian hA.isHermitian
      hRankA b (Fin.natAdd r₁ j) hShift
    have hHi := sortedSpectrum_le_sortedSpectrum_add_of_posSemidef hB.isHermitian hA b
    exact ⟨by simpa only [hγ', hβ, hRead] using hLo, by simpa only [hγ', hβ, hRead] using hHi⟩

end QtSelection.LR.Horn
