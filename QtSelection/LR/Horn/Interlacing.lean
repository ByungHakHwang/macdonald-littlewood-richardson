import QtSelection.LR.Horn.IndexSets.Elementary
import QtSelection.LR.Horn.Inequalities

/-!
# Interlacing from the two-block inequalities

Singletons give the two upper bounds. Complemented singletons and the trace
condition give the two lower bounds.
-/

namespace QtSelection.LR.Horn

/-- The four eigenvalue bounds in the two-block form of Ressayre's criterion. -/
def RessayreInterlacing {r₁ r₂ : ℕ} (α : Fin r₁ → ℝ) (β : Fin r₂ → ℝ)
    (γ : Fin (r₁ + r₂) → ℝ) : Prop :=
  (∀ i : Fin r₁, γ (i.addNat r₂) ≤ α i ∧ α i ≤ γ (Fin.castAdd r₂ i)) ∧
  (∀ j : Fin r₂, γ (Fin.natAdd r₁ j) ≤ β j ∧
    β j ≤ γ (Fin.castLE (Nat.le_add_left r₂ r₁) j))

theorem ressayreInterlacing_of_twoBlock {r₁ r₂ : ℕ} (α : Fin r₁ → ℝ) (β : Fin r₂ → ℝ)
    (γ : Fin (r₁ + r₂) → ℝ) (hTrace : TraceCondition α β γ)
    (hHorn : TwoBlockInequalities α β γ) : RessayreInterlacing α β γ := by
  classical
  constructor
  · intro i
    constructor
    · let k := i.addNat r₂
      have hcard := card_complement_add (I := {i})
        (J := (∅ : Finset (Fin r₂))) (K := {k}) (by simp)
      rw [Finset.compl_empty] at hcard
      have hpi : pi ({k} : Finset (Fin (r₁ + r₂)))ᶜ = pi ({i} : Finset (Fin r₁))ᶜ := by
        apply pi_compl_singleton_eq_of_coheight_eq
        have hi := i.isLt
        change r₁ + r₂ - 1 - (i.val + r₂) = r₁ - 1 - i.val
        omega
      have hcoeff : 0 < coefficient (pi ({i} : Finset (Fin r₁))ᶜ)
          (pi (Finset.univ : Finset (Fin r₂))) (pi ({k} : Finset (Fin (r₁ + r₂)))ᶜ) := by
        rw [pi_univ, hpi, coefficient_bot_right]
        simp
      have h := hHorn {i}ᶜ Finset.univ {k}ᶜ hcard hcoeff
      simpa using (sum_compl_le_iff hTrace {i}ᶜ Finset.univ {k}ᶜ).mpr h
    · let k := Fin.castAdd r₂ i
      have hpi : pi ({k} : Finset (Fin (r₁ + r₂))) = pi ({i} : Finset (Fin r₁)) :=
        pi_singleton_eq_of_val_eq rfl
      have hcoeff : 0 < coefficient (pi ({i} : Finset (Fin r₁)))
          (pi (∅ : Finset (Fin r₂))) (pi ({k} : Finset (Fin (r₁ + r₂)))) := by
        rw [pi_empty, hpi, coefficient_bot_right]
        simp
      simpa using hHorn {i} ∅ {k} (by simp) hcoeff
  · intro j
    constructor
    · let k := Fin.natAdd r₁ j
      have hcard := card_complement_add (I := (∅ : Finset (Fin r₁)))
        (J := {j}) (K := {k}) (by simp)
      rw [Finset.compl_empty] at hcard
      have hpi : pi ({k} : Finset (Fin (r₁ + r₂)))ᶜ = pi ({j} : Finset (Fin r₂))ᶜ := by
        apply pi_compl_singleton_eq_of_coheight_eq
        have hj := j.isLt
        change r₁ + r₂ - 1 - (r₁ + j.val) = r₂ - 1 - j.val
        omega
      have hcoeff : 0 < coefficient (pi (Finset.univ : Finset (Fin r₁)))
          (pi ({j} : Finset (Fin r₂))ᶜ) (pi ({k} : Finset (Fin (r₁ + r₂)))ᶜ) := by
        rw [pi_univ, hpi, coefficient_bot_left]
        simp
      have h := hHorn Finset.univ {j}ᶜ {k}ᶜ hcard hcoeff
      simpa using (sum_compl_le_iff hTrace Finset.univ {j}ᶜ {k}ᶜ).mpr h
    · let k := Fin.castLE (Nat.le_add_left r₂ r₁) j
      have hpi : pi ({k} : Finset (Fin (r₁ + r₂))) = pi ({j} : Finset (Fin r₂)) :=
        pi_singleton_eq_of_val_eq rfl
      have hcoeff : 0 < coefficient (pi (∅ : Finset (Fin r₁)))
          (pi ({j} : Finset (Fin r₂))) (pi ({k} : Finset (Fin (r₁ + r₂)))) := by
        rw [pi_empty, hpi, coefficient_bot_left]
        simp
      simpa using hHorn ∅ {j} {k} (by simp) hcoeff

end QtSelection.LR.Horn
