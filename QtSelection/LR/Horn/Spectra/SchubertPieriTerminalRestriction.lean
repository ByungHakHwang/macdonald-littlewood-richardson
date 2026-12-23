import QtSelection.LR.Horn.Spectra.SchubertPieriCoordinateSpecialization

/-!
# Independent equations for the terminal Pieri section

On planes in the predecessor tail, the supported pencil section
requires the earlier original pivot rows and one normalized pencil
equation. At the special parameter these equations read exactly the
predecessor pivots.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- Ordered surviving coordinates, defined on the full ambient space. -/
def pieriCoordinateRead (S : Finset (Fin n)) : (Fin n → ℂ) →ₗ[ℂ] (Fin S.card → ℂ) :=
  LinearMap.pi fun i ↦ LinearMap.proj (position S i)

theorem pieriCoordinateRead_apply (S : Finset (Fin n)) (x : Fin n → ℂ) (i : Fin S.card) :
    pieriCoordinateRead S x i = x (position S i) := rfl

/-- The independent terminal row equations on the predecessor tail. -/
def pieriTerminalSectionRead (S : Finset (Fin n)) (b : Fin p → Fin n) (j : Fin p) (l : ℕ) (u : ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin p → ℂ) :=
  LinearMap.pi fun i ↦ if i = j then
    (pieriPencilCovector ℂ (pieriCoordinateCut S (b j).val) l u 1).comp (pieriCoordinateRead S)
  else LinearMap.proj (b i)

theorem pieriTerminalSectionRead_apply (S : Finset (Fin n)) (b : Fin p → Fin n) (j : Fin p)
    (l : ℕ) (u : ℂ) (x : Fin n → ℂ) (i : Fin p) :
    pieriTerminalSectionRead S b j l u x i = if i = j then
      pieriPencilCovector ℂ (pieriCoordinateCut S (b j).val) l u 1 (pieriCoordinateRead S x)
    else x (b i) := by
  simp only [pieriTerminalSectionRead, LinearMap.pi_apply]
  by_cases hi : i = j <;> simp [hi]

private theorem pieriPencilCovector_at_zero_coordinate {m i l : ℕ}
    (hi : i < l) (hl : l ≤ m) (x : Fin m → ℂ) :
    pieriPencilCovector ℂ i l 0 1 x = x ⟨i,hi.trans_le hl⟩ := by
  let k : Fin m := ⟨i,hi.trans_le hl⟩
  rw [pieriPencilCovector_apply, Finset.sum_eq_single k]
  · simp [k,hi]
  · intro j _ hj
    by_cases h : i ≤ j.val ∧ j.val < l
    · have hjv : j.val ≠ i := fun hEq ↦ hj (Fin.ext hEq)
      have hne : j.val-i ≠ 0 := by omega
      simp [h,hne]
    · simp [h]
  · simp

/-- At zero the normalized terminal pencil reads the old pivot row
at its last position, just as the unchanged equations do. -/
theorem pieriTerminalSectionRead_zero (S : Finset (Fin n)) (b : Fin p → Fin n) (j : Fin p) (l : ℕ)
    (hj : b j ∈ S) (hi : pieriCoordinateCut S (b j).val < l) (hl : l ≤ S.card) (x : Fin n → ℂ) :
    pieriTerminalSectionRead S b j l 0 x = x ∘ b := by
  let k := (S.orderIsoOfFin rfl).symm ⟨b j,hj⟩
  have hk : position S k = b j :=
    congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨b j,hj⟩)
  have hCut : k.val = pieriCoordinateCut S (b j).val := by
    have h := card_filter_lt_position S k
    rw [hk] at h
    exact h.symm
  funext i
  rw [pieriTerminalSectionRead_apply]
  by_cases hEq : i = j
  · subst i
    rw [ite_eq_left rfl, pieriPencilCovector_at_zero_coordinate hi hl, pieriCoordinateRead_apply,
      show (⟨pieriCoordinateCut S (b j).val,hi.trans_le hl⟩ : Fin S.card) = k from Fin.ext hCut.symm, hk]
    rfl
  · rw [ite_eq_right hEq]
    rfl

end QtSelection.LR.Horn
