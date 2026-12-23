import QtSelection.LR.Horn.Spectra

/-!
# Uniform changes of frame with complementary isolated lines
-/

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- A change of frame of the form identity plus a constant matrix makes the
isolated lines in complementary blocks determine a common scalar operator. -/
theorem eq_smul_one_of_uniform_intertwiner {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {U T S : Square (p+q)} {ρ : ℂ} (hρ : ρ ≠ 0) (hInv : 1 + (q : ℂ) * ρ ≠ 0)
    (hU : ∀ i j, U i j = (1 : Square (p+q)) i j + ρ)
    (hT : ∀ i : Fin p, ∀ j, j ≠ i.castAdd q → T (i.castAdd q) j = 0)
    (hT' : ∀ i : Fin p, ∀ j, j ≠ i.castAdd q → T j (i.castAdd q) = 0)
    (hS : ∀ j : Fin q, ∀ i, i ≠ j.natAdd p → S i (j.natAdd p) = 0)
    (hComm : T * U = U * S) :
    ∃ z : ℂ, T = z • 1 := by
  classical
  let f (i : Fin p) := i.castAdd q
  let g (j : Fin q) := j.natAdd p
  have hfg (i : Fin p) (j : Fin q) : f i ≠ g j := by
    intro h
    have hVal := congrArg Fin.val h
    change i.val = p + j.val at hVal
    omega
  have hDiag (i : Fin p) (j : Fin q) : T (f i) (f i) = S (g j) (g j) := by
    have he := congrFun (congrFun hComm (f i)) (g j)
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single (f i), Finset.sum_eq_single (g j)] at he
    · have hu : U (f i) (g j) ≠ 0 := by
        rwa [hU, Matrix.one_apply_ne (hfg i j), zero_add]
      rw [mul_comm (U (f i) (g j))] at he
      exact mul_right_cancel₀ hu he
    · intro k _ hk
      rw [hS j k hk, mul_zero]
    · simp
    · intro k _ hk
      rw [hT i k hk, zero_mul]
    · simp
  let i₀ : Fin p := ⟨0, hp⟩
  let j₀ : Fin q := ⟨0, hq⟩
  let z := T (f i₀) (f i₀)
  have hTdiag (i : Fin p) : T (f i) (f i) = z :=
    (hDiag i j₀).trans (hDiag i₀ j₀).symm
  have hSdiag (j : Fin q) : S (g j) (g j) = z := (hDiag i₀ j).symm
  let R : Square (p+q) := T-z • 1
  have hRLeft (i : Fin (p+q)) (j : Fin p) : R i (f j) = 0 := by
    by_cases he : i = f j
    · subst i
      simp [R, hTdiag j]
    · simp only [R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne he,
        mul_zero, sub_zero]
      exact hT' j i he
  have hRUMul (i : Fin (p+q)) (j : Fin q) : (R * U) i (g j) = 0 := by
    change ((T-z • 1) * U) i (g j) = 0
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hComm, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single (g j)]
    · rw [hSdiag, mul_comm (U i (g j)), sub_self]
    · intro k _ hk
      rw [hS j k hk, mul_zero]
    · simp
  have hEntry (i j : Fin (p+q)) :
      (R * U) i j = R i j + (∑ k, R i k) * ρ := by
    simp_rw [Matrix.mul_apply, hU, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have he := congrFun (congrFun (Matrix.mul_one R) i) j
    rw [Matrix.mul_apply] at he
    rw [he]
  have hSum (i : Fin (p+q)) : ∑ k, R i k = 0 := by
    let z' := ∑ k : Fin (p+q), R i k
    have hs : ∑ j : Fin q, R i (g j) = z' := by
      simp [z', Fin.sum_univ_add, hRLeft, f, g]
    have he : ∑ j : Fin q, (R i (g j) + z' * ρ) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact (hEntry i (g j)).symm.trans (hRUMul i j)
    rw [Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at he
    have hProd : z' * (1 + (q : ℂ) * ρ) = 0 := by linear_combination he
    exact (mul_eq_zero.mp hProd).resolve_right hInv
  have hR₀ : R = 0 := by
    ext i j
    refine Fin.addCases (fun k ↦ hRLeft i k) (fun k ↦ ?_) j
    have he := (hEntry i (g k)).symm.trans (hRUMul i k)
    change R i (g k) = 0
    simpa only [hSum i, zero_mul, add_zero] using he
  exact ⟨z, sub_eq_zero.mp hR₀⟩

end QtSelection.LR.Horn
