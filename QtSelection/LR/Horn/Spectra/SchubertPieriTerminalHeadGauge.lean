import QtSelection.LR.Horn.Spectra.SchubertPieriTerminalRestriction
import QtSelection.LR.Horn.Spectra.SchubertChevalleyImplicitChart

/-!
# Terminal pencil in the head-coordinate chart

Reversing coordinates replaces one row of the identity by the
normalized pencil covector. Its restricted determinant cuts out the
true terminal section and the gauge is the identity at zero.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- Change a head-coordinate vector to tail coordinates. -/
def pieriReverseRead (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun i : Fin n ↦ LinearMap.proj i.rev

theorem pieriReverseRead_apply (x : Fin n → ℂ) (i : Fin n) : pieriReverseRead n x i = x i.rev := rfl

/-- Reversing coordinates is a linear equivalence. -/
def pieriReverseEquiv (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ Fin.revPerm

theorem pieriReverseEquiv_toLinearMap (n : ℕ) :
    (pieriReverseEquiv n).toLinearMap = pieriReverseRead n :=
  rfl

private def pieriTerminalHeadGaugeMap (S : Finset (Fin n)) (q : Fin n) (l : ℕ) (u : ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun i ↦ if i = q.rev then
    (pieriPencilCovector ℂ (pieriCoordinateCut S q.val) l u 1).comp
      ((pieriCoordinateRead S).comp (pieriReverseRead n))
  else LinearMap.proj i

private theorem pieriTerminalHeadGaugeMap_apply (S : Finset (Fin n)) (q : Fin n) (l : ℕ) (u : ℂ)
    (x : Fin n → ℂ) (i : Fin n) :
    pieriTerminalHeadGaugeMap S q l u x i = if i = q.rev then
      pieriPencilCovector ℂ (pieriCoordinateCut S q.val) l u 1 (pieriCoordinateRead S (pieriReverseRead n x))
    else x i := by
  simp only [pieriTerminalHeadGaugeMap, LinearMap.pi_apply]
  by_cases hi : i = q.rev <;> simp [hi]

/-- The gauge presenting the terminal pencil on head-coordinate columns. -/
def pieriTerminalHeadGauge (S : Finset (Fin n)) (q : Fin n) (l : ℕ) (u : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix' (pieriTerminalHeadGaugeMap S q l u)

theorem pieriTerminalHeadGauge_mulVec_read (S : Finset (Fin n)) (b : Fin p → Fin n) (hb : Function.Injective b)
    (j : Fin p) (l : ℕ) (u : ℂ) (x : Fin n → ℂ) :
    (pieriTerminalHeadGauge S (b j) l u *ᵥ x) ∘ (fun i ↦ (b i).rev) =
      pieriTerminalSectionRead S b j l u (pieriReverseRead n x) := by
  rw [pieriTerminalHeadGauge, LinearMap.toMatrix'_mulVec]
  funext i
  rw [Function.comp_apply, pieriTerminalHeadGaugeMap_apply, pieriTerminalSectionRead_apply]
  by_cases hi : i = j
  · subst i
    simp only [ite_true]
  · have hRev : (b i).rev ≠ (b j).rev := fun h ↦ hi (hb (Fin.rev_injective h))
    rw [ite_eq_right hRev, ite_eq_right hi, pieriReverseRead_apply]

theorem pieriTerminalHeadGauge_zero (S : Finset (Fin n)) (b : Fin p → Fin n)
    (hb : Function.Injective b) (j : Fin p) (l : ℕ)
    (hSurvive : b j ∈ S) (hi : pieriCoordinateCut S (b j).val < l) (hl : l ≤ S.card) :
    pieriTerminalHeadGauge S (b j) l 0 = 1 := by
  have hEq : pieriTerminalHeadGaugeMap S (b j) l 0 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext i
    by_cases h : i = (b j).rev
    · subst i
      have hRead := congrFun (pieriTerminalHeadGauge_mulVec_read S b hb j l 0 x) j
      rw [pieriTerminalHeadGauge, LinearMap.toMatrix'_mulVec, Function.comp_apply,
        pieriTerminalSectionRead_zero S b j l hSurvive hi hl, Function.comp_apply,
        pieriReverseRead_apply] at hRead
      exact hRead
    · rw [pieriTerminalHeadGaugeMap_apply, ite_eq_right h]
      rfl
  rw [pieriTerminalHeadGauge, hEq, LinearMap.toMatrix'_id]

/-- The moving gauge entries are polynomial in the affine pencil parameter. -/
theorem analyticAt_pieriTerminalHeadGauge (S : Finset (Fin n)) (q : Fin n) (l : ℕ) (u : ℂ)
    (i k : Fin n) : AnalyticAt ℂ (fun v ↦ pieriTerminalHeadGauge S q l v i k) u := by
  simp only [pieriTerminalHeadGauge, LinearMap.toMatrix'_apply, pieriTerminalHeadGaugeMap_apply]
  by_cases hi : i = q.rev
  · simp only [ite_eq_left hi, pieriPencilCovector_apply]
    apply Finset.analyticAt_fun_sum
    intro j _
    by_cases h : pieriCoordinateCut S q.val ≤ j.val ∧ j.val < l
    · simp only [ite_eq_left h, one_pow, mul_one]
      exact (analyticAt_id.pow _).mul analyticAt_const
    · simp only [ite_eq_right h, zero_mul]
      exact analyticAt_const
  · simp only [ite_eq_right hi]
    exact analyticAt_const

/-- The weak predecessor support implies that every plane vector lies
in the last predecessor tail after reversing coordinates. -/
theorem reversed_mulVec_mem_pieriTail_of_column_support
    (b : Fin p → Fin n) (hb : StrictAnti b) (j : Fin p) (hj : j.val+1 = p)
    (A : Matrix (Fin n) (Fin p) ℂ)
    (hSupp : ∀ i r, (b i).rev < r → A r i = 0) (v : Fin p → ℂ) :
    pieriReverseRead n (A *ᵥ v) ∈ pieriTail ℂ n (b j).val := by
  apply (mem_pieriTail ℂ).mpr
  intro r hr
  rw [pieriReverseRead_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  have hij : i ≤ j := Fin.le_def.mpr (by have hI := i.isLt; omega)
  have hBound : (b j).rev < r.rev := Fin.rev_lt_rev.mpr hr
  have hEarlier : (b i).rev ≤ (b j).rev := Fin.rev_le_rev.mpr (hb.antitone hij)
  rw [hSupp i r.rev (hEarlier.trans_lt hBound), zero_mul]

end QtSelection.LR.Horn
