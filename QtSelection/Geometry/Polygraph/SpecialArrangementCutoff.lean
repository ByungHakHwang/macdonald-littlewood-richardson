import QtSelection.Geometry.Polygraph.SpecialArrangementNestedBasis

/-!
# Elimination cutoffs of a common ground basis

For each basis vector, take the first arrangement ideal that contains it.
Monotonicity identifies all later memberships, including the nested
special arrangements used for the middle prefix kernel.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι

/-- Imposing a larger minimum number of horizontal zeros increases the
arrangement's vanishing ideal. -/
theorem arrangementIdeal_monotone_count (original : Finset ι) (added : Finset κ) :
    Monotone (fun m : ℕ ↦ arrangementIdeal K ι κ m original added) := by
  intro m n hmn a ha
  apply (mem_arrangementIdeal_iff K ι κ n original added a).mpr
  intro s
  let s' : ArrangementSection ι κ m original added :=
    ⟨s.val, s.property.1, s.property.2.1, hmn.trans s.property.2.2⟩
  exact (mem_arrangementIdeal_iff K ι κ m original added a).mp ha s'

/-- Expanding the eligible originals gives a smaller vanishing ideal. -/
theorem arrangementIdeal_antitone_original (m : ℕ) (added : Finset κ) :
    Antitone (fun original : Finset ι ↦ arrangementIdeal K ι κ m original added) := by
  intro small large h a ha
  apply (mem_arrangementIdeal_iff K ι κ m small added a).mpr
  intro s
  let s' : ArrangementSection ι κ m large added :=
    ⟨s.val, s.property.1.trans h, s.property.2⟩
  exact (mem_arrangementIdeal_iff K ι κ m large added a).mp ha s'

private theorem exists_mem_arrangementIdeal (a : A) (original : Finset ι) (added : Finset κ) :
    ∃ d : ℕ, a ∈ arrangementIdeal K ι κ (d + 1) original added := by
  refine ⟨original.card, ?_⟩
  rw [arrangementIdeal_eq_top_of_card_lt K ι κ (original.card + 1) original added
    (Nat.lt_succ_self original.card)]
  exact Submodule.mem_top

/-- The cutoff is the first degree whose partial elimination ideal contains
the basis vector. -/
def specialArrangementBasisCutoff {β : Type*} (b : Module.Basis β V A)
    (original : Finset ι) (added : Finset κ) (i : β) : ℕ := by
  classical
  exact @Nat.find (fun d ↦ b i ∈ arrangementIdeal K ι κ (d + 1) original added)
    (Classical.decPred _) (exists_mem_arrangementIdeal K ι κ (b i) original added)

/-- The basis vector is selected by the arrangement exactly from its cutoff onward. -/
theorem specialArrangementBasisCutoff_le_iff {β : Type*} (b : Module.Basis β V A)
    (original : Finset ι) (added : Finset κ) (i : β) (d : ℕ) :
    specialArrangementBasisCutoff K ι κ b original added i ≤ d ↔
      b i ∈ arrangementIdeal K ι κ (d + 1) original added := by
  classical
  unfold specialArrangementBasisCutoff
  constructor
  · intro h
    apply arrangementIdeal_monotone_count K ι κ original added (Nat.succ_le_succ h)
    exact Nat.find_spec (exists_mem_arrangementIdeal K ι κ (b i) original added)
  · exact Nat.find_min' (exists_mem_arrangementIdeal K ι κ (b i) original added)

/-- For nested special arrangements the cutoffs are pointwise ordered. -/
theorem specialArrangementBasisCutoff_monotone {β : Type*} (b : Module.Basis β V A)
    (added : Finset κ) {small large : Finset ι} (h : small ⊆ large) :
    specialArrangementBasisCutoff K ι κ b small added ≤
      specialArrangementBasisCutoff K ι κ b large added := by
  intro i
  apply (specialArrangementBasisCutoff_le_iff K ι κ b small added i _).mpr
  apply arrangementIdeal_antitone_original K ι κ _ added h
  exact (specialArrangementBasisCutoff_le_iff K ι κ b large added i _).mp le_rfl

/-- Compatibility with each arrangement gives exactly the cutoff-span
condition used by partial elimination and the nested kernel basis. -/
theorem arrangementIdeal_span_basisCutoff_of_commonBasis {β : Type*} (b : Module.Basis β V A)
    (original : Finset ι) (added : Finset κ)
    (h : ∀ d : ℕ, ∃ s : Set β,
      (arrangementIdeal K ι κ (d + 1) original added).restrictScalars V =
        Submodule.span V (b '' s)) :
    ∀ d : ℕ, (arrangementIdeal K ι κ (d + 1) original added).restrictScalars V =
      Submodule.span V (b '' {i | specialArrangementBasisCutoff K ι κ b original added i ≤ d}) := by
  classical
  intro d
  obtain ⟨s, hs⟩ := h d
  have hSet : s = {i | specialArrangementBasisCutoff K ι κ b original added i ≤ d} := by
    ext i
    change i ∈ s ↔ specialArrangementBasisCutoff K ι κ b original added i ≤ d
    rw [specialArrangementBasisCutoff_le_iff]
    change i ∈ s ↔ b i ∈ (arrangementIdeal K ι κ (d + 1) original added).restrictScalars V
    simp [hs, b.mem_span_image]
  rw [hs, hSet]

end QtSelection.Geometry.Polygraph
