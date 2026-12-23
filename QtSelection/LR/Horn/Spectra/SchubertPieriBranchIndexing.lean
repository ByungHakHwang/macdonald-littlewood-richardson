import QtSelection.LR.Horn.Spectra.SchubertPieriIndexChain
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite indexing of successive Pieri branches

At each degree the interlacing words split according to their unique
immediate predecessor. Summing over all admissible one-step branches
therefore counts each word at the next degree exactly once.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {r n d : ℕ}

/-- The ambient bounded horizontal words at a fixed distance from the
original flag bounds. -/
abbrev BoundedPieriWord (a : Fin r → ℕ) (n d : ℕ) :=
  {b : Fin r → Fin n // PieriInterlacing a (Fin.val ∘ b) ∧
    (∑ j, (b j).val) = (∑ j, a j) + d}

/-- Admissible one-step extensions, at the first changed index of the
extended word. -/
abbrev BoundedPieriNextIndex (a : Fin r → ℕ) (b : BoundedPieriWord a n d) :=
  {i : Fin r // (∀ j, pieriIncrement (Fin.val ∘ b.val) i j < n) ∧
    PieriInterlacing a (pieriIncrement (Fin.val ∘ b.val) i) ∧
    FirstPieriChange a (pieriIncrement (Fin.val ∘ b.val) i) i}

/-- Advance the chosen flag bound by one position. -/
def boundedPieriNextWord (a : Fin r → ℕ) (b : BoundedPieriWord a n d) (i : BoundedPieriNextIndex a b) :
    BoundedPieriWord a n (d+1) := by
  refine ⟨fun j ↦ ⟨pieriIncrement (Fin.val ∘ b.val) i.val j, i.property.1 j⟩, i.property.2.1, ?_⟩
  change (∑ j, pieriIncrement (Fin.val ∘ b.val) i.val j) = (∑ j, a j) + (d+1)
  rw [sum_pieriIncrement]
  change (∑ j, (b.val j).val) + 1 = (∑ j, a j) + (d+1)
  rw [b.property.2, Nat.add_assoc]

private theorem boundedPieriNextWord_val (a : Fin r → ℕ) (b : BoundedPieriWord a n d)
    (i : BoundedPieriNextIndex a b) :
    (Fin.val ∘ (boundedPieriNextWord a b i).val) = pieriIncrement (Fin.val ∘ b.val) i.val := rfl

/-- The canonical predecessor partitions all bounded next words into
the one-step extensions of their predecessors. -/
def boundedPieriNextWordEquiv (a : Fin r → ℕ) :
    (Σ b : BoundedPieriWord a n d, BoundedPieriNextIndex a b) ≃ BoundedPieriWord a n (d+1) := by
  classical
  refine Equiv.ofBijective (fun x ↦ boundedPieriNextWord a x.1 x.2) ⟨?_, ?_⟩
  · rintro ⟨b,i⟩ ⟨b',i'⟩ h
    change boundedPieriNextWord a b i = boundedPieriNextWord a b' i' at h
    have hInc := congrArg (fun x : BoundedPieriWord a n (d+1) ↦ Fin.val ∘ x.val) h
    rw [boundedPieriNextWord_val, boundedPieriNextWord_val] at hInc
    have hFirst := i'.property.2.2
    rw [← hInc] at hFirst
    have hij := i.property.2.2.index_eq hFirst
    have hB : b = b' := by
      apply Subtype.ext
      funext j
      apply Fin.ext
      have hj := congrFun hInc j
      simp only [pieriIncrement, Function.comp_apply, hij] at hj
      omega
    subst b'
    exact congrArg (Sigma.mk b) (Subtype.ext hij)
  · intro c
    let w := Fin.val ∘ c.val
    have hne : w ≠ a := by
      intro h
      have hSum := c.property.2
      change (∑ j, w j) = (∑ j, a j) + (d+1) at hSum
      rw [h] at hSum
      omega
    obtain ⟨b, ⟨hB, i, hi, hInc⟩, _⟩ := existsUnique_pieriPredecessor c.property.1 hne
    have hlt (j : Fin r) : b j < n := by
      have hEq := congrFun hInc j
      have hStep : b j ≤ w j := by
        change pieriIncrement b i j = w j at hEq
        rw [← hEq]
        exact Nat.le_add_right _ _
      exact hStep.trans_lt (c.val j).isLt
    let B : BoundedPieriWord a n d := ⟨fun j ↦ ⟨b j, hlt j⟩, hB, by
      have hTotal := sum_pieriIncrement b i
      rw [hInc, show (∑ j, w j) = _ from c.property.2] at hTotal
      change (∑ j, b j) = (∑ j, a j) + d
      omega⟩
    let I : BoundedPieriNextIndex a B := ⟨i, fun j ↦ by
      change pieriIncrement b i j < n
      rw [hInc]
      exact (c.val j).isLt, hInc ▸ c.property.1, hInc ▸ hi⟩
    refine ⟨⟨B,I⟩, Subtype.ext ?_⟩
    funext j
    apply Fin.ext
    exact congrFun hInc j

/-- Sum the counts after one specialization over the next layer of
interlacing words. -/
theorem sum_boundedPieriNextWords (a : Fin r → ℕ)
    [Fintype (BoundedPieriWord a n d)] [Fintype (BoundedPieriWord a n (d+1))]
    [∀ b : BoundedPieriWord a n d, Fintype (BoundedPieriNextIndex a b)]
    (f : BoundedPieriWord a n (d+1) → ℕ) :
    (∑ b : BoundedPieriWord a n d, ∑ i : BoundedPieriNextIndex a b, f (boundedPieriNextWord a b i)) =
      ∑ c, f c := by
  calc
    _ = ∑ x : Σ b : BoundedPieriWord a n d, BoundedPieriNextIndex a b, f (boundedPieriNextWord a x.1 x.2) := by
      rw [Fintype.sum_sigma]
    _ = _ := Fintype.sum_equiv (boundedPieriNextWordEquiv a) _ _ (fun _ ↦ rfl)

end QtSelection.LR.Horn
