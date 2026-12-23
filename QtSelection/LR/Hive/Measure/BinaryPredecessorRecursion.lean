import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

/-!
# Realizations with binary predecessor equations

For a finite set of classes, suppose any class with predecessors has a
unique predecessor pair up to order, and each predecessor has smaller rank
than the class. A single root with no predecessors generates a nonnegative
solution, positive precisely on its descendants.
-/

namespace QtSelection.LR.Hive.Measure

/-- An input of a binary predecessor equation, with either order of the inputs. -/
def BinaryPredecessor {κ : Type*} (adds : κ → κ → κ → Prop) (a c : κ) : Prop :=
  ∃ b, adds a b c ∨ adds b a c

/-- Set one root to `1` and all other roots to `0`, then add the two
predecessor values at each class that has an incoming equation. -/
theorem exists_binaryPredecessor_realization {κ : Type*} [Finite κ]
    (rank : κ → ℝ) (adds : κ → κ → κ → Prop) (root : κ)
    (hRank : ∀ {a b c}, adds a b c → rank a < rank c ∧ rank b < rank c)
    (hUnique : ∀ {a b a' b' c}, adds a b c → adds a' b' c →
      (a = a' ∧ b = b') ∨ (a = b' ∧ b = a'))
    (hRoot : ¬ ∃ a b, adds a b root) :
    ∃ v : κ → ℝ, (∀ c, 0 ≤ v c) ∧ v root = 1 ∧
      (∀ {a b c}, adds a b c → v c = v a + v b) ∧
      ∀ c, 0 < v c ↔ Relation.ReflTransGen (BinaryPredecessor adds) root c := by
  classical
  let hasParents (c : κ) := ∃ a b, adds a b c
  let parents (c : κ) (h : hasParents c) : κ × κ :=
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hParents (c : κ) (h : hasParents c) : adds (parents c h).1 (parents c h).2 c :=
    Classical.choose_spec (Classical.choose_spec h)
  let lower (a c : κ) := rank a < rank c
  let _ : IsTrans κ lower := ⟨fun _ _ _ h₁ h₂ ↦ lt_trans h₁ h₂⟩
  let _ : Std.Irrefl lower := ⟨fun _ ↦ lt_irrefl _⟩
  have hWellFounded : WellFounded lower := Finite.wellFounded_of_trans_of_irrefl lower
  let step (c : κ) (previous : ∀ a, lower a c → ℝ) : ℝ :=
    if h : hasParents c then
      previous (parents c h).1 (hRank (hParents c h)).1 +
        previous (parents c h).2 (hRank (hParents c h)).2
    else if c = root then 1 else 0
  let v := hWellFounded.fix step
  have hValue (c : κ) (h : hasParents c) : v c = v (parents c h).1 + v (parents c h).2 := by
    change hWellFounded.fix step c = _
    conv_lhs => rw [WellFounded.fix_eq hWellFounded step c]
    simp only [step, dite_eq_left h, v]
  have hSource (c : κ) (h : ¬ hasParents c) : v c = if c = root then 1 else 0 := by
    change hWellFounded.fix step c = _
    conv_lhs => rw [WellFounded.fix_eq hWellFounded step c]
    simp only [step, dite_eq_right h]
  have hOne : v root = 1 := by rw [hSource root hRoot, ite_eq_left rfl]
  have hAdd {a b c : κ} (h : adds a b c) : v c = v a + v b := by
    let hIncoming : hasParents c := ⟨a, b, h⟩
    rcases hUnique (hParents c hIncoming) h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [hValue c hIncoming, h₁, h₂]
    · rw [hValue c hIncoming, h₁, h₂, add_comm]
  have hForward (c : κ) : 0 ≤ v c ∧
      (0 < v c → Relation.ReflTransGen (BinaryPredecessor adds) root c) := by
    induction c using hWellFounded.induction with
    | h c ih =>
      by_cases h : hasParents c
      · let a := (parents c h).1
        let b := (parents c h).2
        have hEquation : adds a b c := hParents c h
        have ha := ih a (hRank hEquation).1
        have hb := ih b (hRank hEquation).2
        rw [hAdd hEquation]
        refine ⟨add_nonneg ha.1 hb.1, fun hPos ↦ ?_⟩
        by_cases haPos : 0 < v a
        · exact (ha.2 haPos).tail ⟨b, Or.inl hEquation⟩
        have hbPos : 0 < v b := by
          by_contra! hNot
          exact hPos.not_ge (add_nonpos (le_of_not_gt haPos) hNot)
        exact (hb.2 hbPos).tail ⟨a, Or.inr hEquation⟩
      · by_cases hc : c = root
        · subst c
          exact ⟨hOne.symm ▸ zero_le_one, fun _ ↦ .refl⟩
        · simp only [hSource c h, ite_eq_right hc, le_refl, lt_irrefl, false_implies, and_self]
  refine ⟨v, fun c ↦ (hForward c).1, hOne, hAdd, fun c ↦ ⟨(hForward c).2, ?_⟩⟩
  intro hReach
  induction hReach with
  | refl => simpa only [hOne] using (zero_lt_one : (0 : ℝ) < 1)
  | @tail a c _ hTransfer ih =>
    obtain ⟨b, h | h⟩ := hTransfer
    · rw [hAdd h]
      exact add_pos_of_pos_of_nonneg ih (hForward b).1
    · rw [hAdd h]
      exact add_pos_of_nonneg_of_pos (hForward b).1 ih

end QtSelection.LR.Hive.Measure
