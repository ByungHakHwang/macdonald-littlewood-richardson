import QtSelection.LR.Horn.Spectra.SchubertPieriLayerRelativeStep
import QtSelection.LR.Horn.Spectra.SchubertPieriHardCountRecursion
import QtSelection.LR.Horn.Spectra.SchubertPieriCanonicalTerminalCount

/-!
# Count conservation for a first-position layer

The completed word remains constant as the first pivot advances.
The generic cardinality of that hard layer is therefore the same
terminal count throughout its successor chain, including overflow.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d t : ℕ}

private theorem firstPieriChange_complete (a : Fin p → Fin n)
    (b : BoundedPieriWord (Fin.val ∘ a) n t) (z : Fin p) (hz : z.val = 0)
    (ht : t ≤ d) (hFit : (b.val z).val+(d-t) < n)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b.val) z) :
    FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ (completeFirstPieriWord a b z hz ht hFit).val) z := by
  refine ⟨?_,fun i hi ↦ ?_⟩
  · change (a z).val < ((Function.update b.val z (⟨(b.val z).val+(d-t),hFit⟩ : Fin n)) z).val
    rw [Function.update_self]
    exact hFirst.1.trans_le (Nat.le_add_right _ _)
  · have h : i.val < z.val := hi
    omega

/-- The stationary first-position count is the terminal count of its
completion, or zero once that completion leaves the rectangle. -/
theorem schubertPieriLayerCount_first_eq_hard
    [Finite (SchubertLabel n p)]
    (hp₀ : 0 < p) (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hd : d ≤ n-p) (ht : t ≤ d) (hDeg : C.val.card = A.val.card+B.val.card+d)
    (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t)
    (hFirst : FirstPieriChange (Fin.val ∘ schubertPieriWord hp B) (Fin.val ∘ b.val) ⟨0,hp₀⟩)
    (m : ℕ) (hM : PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd ht b ⟨0,hp₀⟩) m) :
    m = hardFirstPieriCount (schubertPieriWord hp B) b ⟨0,hp₀⟩ rfl ht
      (fun c ↦ schubertIntersectionNumber hp A (schubertPieriWordEquivHorizontalCover hp B c).val C) := by
  let a := schubertPieriWord hp B
  let z : Fin p := ⟨0,hp₀⟩
  unfold hardFirstPieriCount
  by_cases hFit : (b.val z).val+(d-t) < n
  · rw [dite_eq_left hFit]
    let c := completeFirstPieriWord a b z rfl ht hFit
    have hC : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ c.val) z :=
      firstPieriChange_complete a b z rfl ht hFit hFirst
    have hWithin : (c.val z).val+(d-d) < n := by simpa only [Nat.sub_self,Nat.add_zero] using (c.val z).isLt
    have hEq (y : Fin 3 × Fin n × Fin n → ℂ) :
        schubertPieriLayerFiber hp₀ hp A B C hd ht b z y =
          schubertPieriLayerFiber hp₀ hp A B C hd le_rfl c z y := by
      rw [schubertPieriLayerFiber_first_fit hp₀ hp A B C hd ht b z rfl hFit y,
        schubertPieriLayerFiber_first_fit hp₀ hp A B C hd le_rfl c z rfl hWithin y,
        completeFirstPieriWord_terminal]
    have hCCount : PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd le_rfl c z) m :=
      hM.congr_of_invertibleMiddle fun y _ ↦ hEq y
    exact schubertPieriLayerTerminalCount_eq_schubertIntersectionNumber hp₀ hp A B C hd hDeg c z hC m hCCount
  · rw [dite_eq_right hFit]
    apply hM.zero_of_empty
    intro y
    rw [schubertPieriLayerFiber_first_overflow hp₀ hp A B C hd ht b z rfl hFit y]
    infer_instance

/-- The canonical first-position count equals the sum of the stationary
counts of its bounded one-step successors. -/
theorem schubertPieriLayerCount_step_first
    [Finite (SchubertLabel n p)]
    (hp₀ : 0 < p) (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hd : d ≤ n-p) (ht : t < d) (hDeg : C.val.card = A.val.card+B.val.card+d)
    (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t)
    (hFirst : FirstPieriChange (Fin.val ∘ schubertPieriWord hp B) (Fin.val ∘ b.val) ⟨0,hp₀⟩)
    [Fintype (BoundedPieriNextIndex (Fin.val ∘ schubertPieriWord hp B) b)]
    (m : ℕ) (f : BoundedPieriNextIndex (Fin.val ∘ schubertPieriWord hp B) b → ℕ)
    (hParent : PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd ht.le b ⟨0,hp₀⟩) m)
    (hChildren : ∀ i, PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd (Nat.succ_le_of_lt ht)
      (boundedPieriNextWord (Fin.val ∘ schubertPieriWord hp B) b i) i.val) (f i)) :
    m = ∑ i, f i := by
  classical
  let a := schubertPieriWord hp B
  let z : Fin p := ⟨0,hp₀⟩
  let F (c : BoundedPieriWord (Fin.val ∘ a) n d) :=
    schubertIntersectionNumber hp A (schubertPieriWordEquivHorizontalCover hp B c).val C
  calc
    m = hardFirstPieriCount a b z rfl ht.le F :=
      schubertPieriLayerCount_first_eq_hard hp₀ hp A B C hd ht.le hDeg b hFirst m hParent
    _ = ∑ i : BoundedPieriNextIndex (Fin.val ∘ a) b,
        hardFirstPieriCount a (boundedPieriNextWord (Fin.val ∘ a) b i) z rfl (Nat.succ_le_of_lt ht) F :=
      hardFirstPieriCount_step a b z rfl hFirst ht F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      let e := pieriStageSuccessorEquivBoundedNextIndex a b z hFirst
      let s := e.symm i
      have hIdx : s.val.2 = i.val :=
        congrArg (fun k : BoundedPieriNextIndex (Fin.val ∘ a) b ↦ k.val) (e.apply_symm_apply i)
      have hi : i.val = z := by
        apply Fin.ext
        have hLe : s.val.2.val ≤ z.val := s.property.1
        rw [hIdx] at hLe
        change i.val.val ≤ 0 at hLe
        exact Nat.le_zero.mp hLe
      have hFirstI : FirstPieriChange (Fin.val ∘ a)
          (Fin.val ∘ (boundedPieriNextWord (Fin.val ∘ a) b i).val) z :=
        hi ▸ i.property.2.2
      have hCI : PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd (Nat.succ_le_of_lt ht)
          (boundedPieriNextWord (Fin.val ∘ a) b i) z) (f i) := hi ▸ hChildren i
      exact (schubertPieriLayerCount_first_eq_hard hp₀ hp A B C hd (Nat.succ_le_of_lt ht) hDeg
        (boundedPieriNextWord (Fin.val ∘ a) b i) hFirstI (f i) hCI).symm

end QtSelection.LR.Horn
