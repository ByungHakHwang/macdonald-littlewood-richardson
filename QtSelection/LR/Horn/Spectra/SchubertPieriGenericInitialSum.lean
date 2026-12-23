import QtSelection.LR.Horn.Spectra.SchubertPieriCountReindex

/-!
# The generic initial Pieri sum

The actual four-flag count and the initial branch counts agree on
a common principal open, so the first bounded layer has that sum.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev FrameIndex (n : ℕ) := Fin 3 × Fin n × Fin n
private abbrev Frames (n : ℕ) := FrameIndex n → ℂ

/-- The four-flag count becomes the first sum in the word recursion. -/
theorem schubertPieriGenericInitialSum_eq_boundedLayer
    (K : Fin 4 → Finset (Fin n)) (a : Fin p → Fin n) (ha : StrictAnti a) (O : Finset (Fin n))
    [Fintype (BoundedPieriWord (Fin.val ∘ a) n 1)]
    (fourFlagCount : ℕ) (firstCount : BoundedPieriWord (Fin.val ∘ a) n 1 → ℕ)
    (hInitial : ∃ f : MvPolynomial (FrameIndex n) ℂ, f ≠ 0 ∧ ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 →
      fourFlagCount = ∑ j : Fin p, Nat.card (InitialPieriBranchFiber K y a O j))
    (hCounts : ∀ w : BoundedPieriWord (Fin.val ∘ a) n 1,
      ∃ f : MvPolynomial (FrameIndex n) ℂ, f ≠ 0 ∧ ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 →
        Nat.card (InitialPieriBranchFiber K y a O ((boundedPieriFirstWordEquiv a ha).symm w).val) = firstCount w) :
    fourFlagCount = ∑ w : BoundedPieriWord (Fin.val ∘ a) n 1, firstCount w := by
  classical
  obtain ⟨f,hf,hF⟩ := hInitial
  choose g hg hG using hCounts
  let P := f * ∏ w, g w
  have hP : P ≠ 0 := mul_ne_zero hf (Finset.prod_ne_zero_iff.mpr fun w _ ↦ hg w)
  obtain ⟨y,hy⟩ := (dense_eval_ne_zero hP).nonempty
  change MvPolynomial.eval y P ≠ 0 at hy
  simp only [P,map_mul,map_prod,mul_ne_zero_iff] at hy
  rw [hF y hy.1, sum_initialPieriBranchFiber_eq_sum_boundedFirstLayer K y a ha O]
  apply Finset.sum_congr rfl
  intro w hw
  exact hG w y (Finset.prod_ne_zero_iff.mp hy.2 w hw)

end QtSelection.LR.Horn
