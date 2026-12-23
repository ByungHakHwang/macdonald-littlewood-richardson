import QtSelection.LR.Horn.Spectra.SchubertPieriLayerFiber
import QtSelection.LR.Horn.Spectra.SchubertPieriTerminalCount

/-!
# The count of the canonical terminal Pieri layer

At the final layer the first-position completion preserves the
word, and the relative branches have no omitted rows. The same open
of the three-frame parameter space computes the ordinary Schubert
intersection counts for every terminal word.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

/-- A single principal open computes the canonical terminal layer
counts for every choice of terminal word and first changed position. -/
theorem exists_principal_open_schubertPieriLayerTerminalCounts
    (hp₀ : 0 < p) (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hd : d ≤ n-p) (hD : C.val.card = A.val.card + B.val.card + d) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 →
      (∀ i, (parameterFrameMatrix y i).det ≠ 0) ∧
      ∀ (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n d) (j : Fin p),
        FirstPieriChange (Fin.val ∘ schubertPieriWord hp B) (Fin.val ∘ b.val) j →
        Finite (schubertPieriLayerFiber hp₀ hp A B C hd le_rfl b j y) ∧
        Nat.card (schubertPieriLayerFiber hp₀ hp A B C hd le_rfl b j y) =
          schubertIntersectionNumber hp A (schubertPieriWordEquivHorizontalCover hp B b).val C := by
  let _ := schubertLabelFintype hp
  obtain ⟨f,hf,hOpen⟩ := exists_principal_open_schubertHorizontalCoverData hp A B C hD
  refine ⟨f,hf,fun y hy ↦ ?_⟩
  obtain ⟨hInv,hCover⟩ := hOpen y hy
  refine ⟨hInv,fun b j hFirst ↦ ?_⟩
  let a := schubertPieriWord hp B
  let z : Fin p := ⟨0,hp₀⟩
  let M := schubertPieriWordEquivHorizontalCover hp B b
  let K := schubertTripleHeadIndices hp A M.val C
  obtain ⟨hFin,hCard,_,_⟩ := hCover M
  have ha := strictAnti_schubertPieriWord hp B
  let e : schubertPieriLayerFiber hp₀ hp A B C hd le_rfl b j y ≃ HeadFlagIncidenceFiber K p y := by
    by_cases hJ : j = z
    · have hFit : (b.val z).val+(d-d) < n := by simp
      have hEq := schubertPieriLayerFiber_first_fit hp₀ hp A B C hd le_rfl b j hJ hFit y
      dsimp only at hEq
      rw [completeFirstPieriWord_terminal] at hEq
      rw [hEq]
      exact headFlagIncidenceFiberEquiv K p y
    · have hEq := schubertPieriLayerFiber_relative hp₀ hp A B C hd le_rfl b j hJ y
      dsimp only at hEq
      let O := pieriStageOmissions a ha z (d-d) ((Nat.sub_le _ _).trans hd)
      have hO : O = ∅ := Finset.card_eq_zero.mp (by rw [card_pieriStageOmissions, Nat.sub_self])
      rw [hEq]
      change schubertPieriRelativeFiber K a b.val j O y ≃ HeadFlagIncidenceFiber K p y
      rw [hO]
      exact schubertPieriRelativeFiber_empty_equivHeadFlag K a b.val ha
        (fun _ _ h ↦ b.property.1.strictAnti h) (headSlots_schubertPieriWordEquivHorizontalCover hp B b)
        j hFirst.1 y (hInv 1)
  exact ⟨Finite.of_equiv _ e.symm,(Nat.card_congr e).trans hCard⟩

/-- Any constant count on a nonempty principal open of the terminal
layer equals the ordinary Schubert intersection number. -/
theorem schubertPieriLayerTerminalCount_eq_schubertIntersectionNumber
    (hp₀ : 0 < p) (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hd : d ≤ n-p) (hD : C.val.card = A.val.card + B.val.card + d)
    (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n d) (j : Fin p)
    (hFirst : FirstPieriChange (Fin.val ∘ schubertPieriWord hp B) (Fin.val ∘ b.val) j)
    (m : ℕ) (hCount : ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 →
        Nat.card (schubertPieriLayerFiber hp₀ hp A B C hd le_rfl b j y) = m) :
    m = schubertIntersectionNumber hp A (schubertPieriWordEquivHorizontalCover hp B b).val C := by
  obtain ⟨f,hf,hF⟩ := hCount
  obtain ⟨g,hg,hG⟩ := exists_principal_open_schubertPieriLayerTerminalCounts hp₀ hp A B C hd hD
  obtain ⟨y,hy⟩ := (dense_eval_ne_zero (mul_ne_zero hf hg)).nonempty
  change MvPolynomial.eval y (f*g) ≠ 0 at hy
  rw [map_mul, mul_ne_zero_iff] at hy
  exact (hF y hy.1).symm.trans ((hG y hy.2).2 b j hFirst).2

end QtSelection.LR.Horn
