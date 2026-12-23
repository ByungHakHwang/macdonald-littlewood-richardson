import QtSelection.Geometry.Polygraph.CoordinateRing

/-!
# Closed subspace arrangements in a polygraph

On each assignment section, choose original labels outside the image of the
specified additional labels and set their horizontal coordinates to zero.
The union recovers Haiman's arrangements when both sets of labels are initial
segments.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open MvPolynomial

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ

/-- Set selected horizontal coordinates to zero on the original ordered plane. -/
def eraseHorizontal (T : Finset ι) : B →ₐ[R] B :=
  aeval fun v : ι × Bool ↦ if v.2 = false ∧ v.1 ∈ T then 0 else X v

@[simp]
theorem eraseHorizontal_vertical (T : Finset ι) (i : ι) :
    eraseHorizontal R ι T (X (i, true)) = X (i, true) := by
  simp [eraseHorizontal]

@[simp]
theorem eraseHorizontal_horizontal (T : Finset ι) (i : ι) :
    eraseHorizontal R ι T (X (i, false)) = if i ∈ T then 0 else X (i, false) := by
  simp [eraseHorizontal]

@[simp]
theorem eraseHorizontal_empty : eraseHorizontal R ι ∅ = AlgHom.id R B := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  cases b <;> simp

/-- An admissible section and a set of horizontal coordinates which vanish on it. -/
def ArrangementSection (m : ℕ) (original : Finset ι) (added : Finset κ) :=
  {p : (κ → ι) × Finset ι // p.2 ⊆ original ∧ Disjoint p.2 (added.image p.1) ∧ m ≤ p.2.card}

/-- Restrict a polygraph function to one coordinate subspace of the arrangement. -/
def arrangementSectionEval {m : ℕ} {original : Finset ι} {added : Finset κ}
    (s : ArrangementSection ι κ m original added) : A →ₐ[R] B :=
  (eraseHorizontal R ι s.val.2).comp (restrict R ι κ s.val.1)

/-- The ideal of the reduced union of the chosen coordinate subspaces. -/
def arrangementIdeal (m : ℕ) (original : Finset ι) (added : Finset κ) : Ideal A :=
  ⨅ s : ArrangementSection ι κ m original added, RingHom.ker (arrangementSectionEval R ι κ s).toRingHom

theorem mem_arrangementIdeal_iff (m : ℕ) (original : Finset ι) (added : Finset κ) (p : A) :
    p ∈ arrangementIdeal R ι κ m original added ↔
      ∀ s : ArrangementSection ι κ m original added, arrangementSectionEval R ι κ s p = 0 :=
  Ideal.mem_iInf

theorem arrangementIdeal_isRadical [IsReduced R] (m : ℕ) (original : Finset ι) (added : Finset κ) :
    (arrangementIdeal R ι κ m original added).IsRadical := by
  intro p hp
  obtain ⟨a, ha⟩ := Ideal.mem_radical_iff.mp hp
  apply (mem_arrangementIdeal_iff R ι κ m original added p).mpr
  intro s
  apply IsNilpotent.eq_zero
  refine ⟨a, ?_⟩
  rw [← map_pow]
  exact (mem_arrangementIdeal_iff R ι κ m original added (p ^ a)).mp ha s

@[simp]
theorem arrangementIdeal_zero (original : Finset ι) (added : Finset κ) :
    arrangementIdeal R ι κ 0 original added = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro p hp
  apply Ideal.mem_bot.mpr
  apply toSections_injective R ι κ
  funext f
  let s : ArrangementSection ι κ 0 original added := ⟨(f, ∅), by simp⟩
  have h := (mem_arrangementIdeal_iff R ι κ 0 original added p).mp hp s
  change eraseHorizontal R ι ∅ (restrict R ι κ f p) = 0 at h
  rw [eraseHorizontal_empty, AlgHom.id_apply] at h
  exact h

theorem arrangementIdeal_eq_top_of_card_lt (m : ℕ) (original : Finset ι) (added : Finset κ)
    (h : original.card < m) : arrangementIdeal R ι κ m original added = ⊤ := by
  apply top_unique
  intro p _
  apply (mem_arrangementIdeal_iff R ι κ m original added p).mpr
  intro s
  exact (Nat.not_lt_of_ge (s.property.2.2.trans (Finset.card_le_card s.property.1)) h).elim

end QtSelection.Geometry.Polygraph
