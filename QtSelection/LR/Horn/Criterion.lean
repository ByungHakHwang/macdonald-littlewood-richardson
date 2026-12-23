import QtSelection.LR.Horn.IntegralLists
import QtSelection.LR.Horn.RankZero
import QtSelection.LR.Horn.Spectra

/-!
# The integral and rational two-block spectral criterion

The spectral descriptions in the classical Horn theorem and the sufficient
direction of Ressayre's bounded-length theorem appear as explicit hypotheses.
The reduction to those results uses the index identities, interlacing and
common denominator of the three input lists.
-/

namespace QtSelection.LR.Horn

/-- The classical Horn theorem for decreasing real eigenvalue lists of size `n`. -/
def ClassicalHornCriterion (n : ℕ) : Prop :=
  ∀ (α β γ : Fin n → ℝ), Antitone α → Antitone β → Antitone γ →
    (HermitianSpectra α β γ ↔ TraceCondition α β γ ∧ ClassicalInequalities α β γ)

/-- The direction of the partition case of classical Horn used for realization. -/
def IntegralHornRealization (n : ℕ) : Prop :=
  ∀ (D E F : YoungDiagram), D.colLen 0 ≤ n → E.colLen 0 ≤ n → F.colLen 0 ≤ n →
    0 < coefficient D E F → HermitianSpectra (diagramSpectrum (n := n) D)
      (diagramSpectrum E) (diagramSpectrum F)

/-- The sufficient direction of Ressayre's bounded-length criterion. -/
def RessayreSufficiency (r₁ r₂ : ℕ) : Prop :=
  ∀ (D E F : YoungDiagram), D.colLen 0 ≤ r₁ → E.colLen 0 ≤ r₂ → F.colLen 0 ≤ r₁ + r₂ →
    TraceCondition (diagramSpectrum (n := r₁) D) (diagramSpectrum (n := r₂) E)
      (diagramSpectrum (n := r₁ + r₂) F) →
    RessayreInterlacing (diagramSpectrum (n := r₁) D) (diagramSpectrum (n := r₂) E)
      (diagramSpectrum F) →
    RessayreInequalities (diagramSpectrum (n := r₁) D) (diagramSpectrum (n := r₂) E)
      (diagramSpectrum F) →
    0 < coefficient D E F

/-- The two-block inequality tests for integral lists imply positivity of their LR coefficient. -/
theorem coefficient_pos_of_twoBlockInequalities {r₁ r₂ : ℕ} (hRessayre : RessayreSufficiency r₁ r₂)
    {D E F : YoungDiagram} (hD : D.colLen 0 ≤ r₁) (hE : E.colLen 0 ≤ r₂)
    (hF : F.colLen 0 ≤ r₁ + r₂)
    (hTrace : TraceCondition (diagramSpectrum (n := r₁) D) (diagramSpectrum (n := r₂) E)
      (diagramSpectrum (n := r₁ + r₂) F))
    (hTests : TwoBlockInequalities (diagramSpectrum (n := r₁) D)
      (diagramSpectrum (n := r₂) E) (diagramSpectrum F)) : 0 < coefficient D E F :=
  hRessayre D E F hD hE hF hTrace (ressayreInterlacing_of_twoBlock _ _ _ hTrace hTests)
    (ressayreInequalities_of_twoBlock hTrace hTests)

/-- Integral lists satisfying the two-block inequality tests have a positive semidefinite realization. -/
theorem twoBlockSpectra_of_integral {r₁ r₂ : ℕ} (hIntegral : IntegralHornRealization (r₁ + r₂))
    (hRessayre : RessayreSufficiency r₁ r₂)
    {D E F : YoungDiagram} (hD : D.colLen 0 ≤ r₁) (hE : E.colLen 0 ≤ r₂)
    (hF : F.colLen 0 ≤ r₁ + r₂)
    (hTrace : TraceCondition (diagramSpectrum (n := r₁) D) (diagramSpectrum (n := r₂) E)
      (diagramSpectrum (n := r₁ + r₂) F))
    (hTests : TwoBlockInequalities (diagramSpectrum (n := r₁) D)
      (diagramSpectrum (n := r₂) E) (diagramSpectrum F)) :
    TwoBlockSpectra (diagramSpectrum (n := r₁) D) (diagramSpectrum (n := r₂) E)
      (diagramSpectrum F) := by
  apply (twoBlockSpectra_iff_hermitian (diagramSpectrum_nonneg D) (diagramSpectrum_nonneg E)).2
  rw [padSpectrum_diagramSpectrum hD, padSpectrum_diagramSpectrum hE]
  exact hIntegral D E F (by omega) (by omega) hF
    (coefficient_pos_of_twoBlockInequalities hRessayre hD hE hF hTrace hTests)

/-- Rational lists reduce to the integral case by clearing one common denominator. -/
theorem twoBlockSpectra_of_rational {r₁ r₂ : ℕ} (hIntegral : IntegralHornRealization (r₁ + r₂))
    (hRessayre : RessayreSufficiency r₁ r₂)
    {α : Fin r₁ → ℚ} {β : Fin r₂ → ℚ} {γ : Fin (r₁ + r₂) → ℚ}
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ i, 0 ≤ β i) (hγ₀ : ∀ i, 0 ≤ γ i)
    (hTrace : TraceCondition (fun i ↦ (α i : ℝ)) (fun i ↦ (β i : ℝ)) (fun i ↦ (γ i : ℝ)))
    (hTests : TwoBlockInequalities (fun i ↦ (α i : ℝ)) (fun i ↦ (β i : ℝ)) (fun i ↦ (γ i : ℝ))) :
    TwoBlockSpectra (fun i ↦ (α i : ℝ)) (fun i ↦ (β i : ℝ)) (fun i ↦ (γ i : ℝ)) := by
  obtain ⟨d, D, E, F, hd, hD, hE, hF, ha, hb, hc⟩ :=
    exists_diagrams_of_rationalSpectra α β γ hα hβ hγ hα₀ hβ₀ hγ₀
  have hTraceScaled := traceCondition_scale (d : ℝ) hTrace
  have hTestsScaled := twoBlockInequalities_scale (Nat.cast_nonneg (α := ℝ) d) hTests
  rw [← ha, ← hb, ← hc] at hTraceScaled hTestsScaled
  have hScaled := twoBlockSpectra_of_integral hIntegral hRessayre hD hE hF hTraceScaled hTestsScaled
  rw [ha, hb, hc] at hScaled
  have hInv : (d : ℝ)⁻¹ * (d : ℝ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')
  simpa only [← mul_assoc, hInv, one_mul] using
    twoBlockSpectra_smul hScaled (c := (d : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg d))

/-- The two-block characterization for an empty second input is unconditional. -/
theorem twoBlockSpectra_iff_trace_and_inequalities_zero_right {r : ℕ}
    (α : Fin r → ℝ) (β : Fin 0 → ℝ) (γ : Fin r → ℝ)
    (hα : Antitone α) (hα₀ : ∀ i, 0 ≤ α i) :
    TwoBlockSpectra α β γ ↔ TraceCondition α β γ ∧ TwoBlockInequalities α β γ := by
  rw [twoBlockSpectra_zero_right_iff, trace_and_twoBlock_iff_right_zero]
  simp [hα, hα₀, eq_comm]

/-- The two-block characterization for an empty first input is unconditional. -/
theorem twoBlockSpectra_iff_trace_and_inequalities_zero_left {r : ℕ}
    (α : Fin 0 → ℝ) (β : Fin r → ℝ) (γ : Fin (0 + r) → ℝ)
    (hβ : Antitone β) (hβ₀ : ∀ i, 0 ≤ β i) :
    TwoBlockSpectra α β γ ↔ TraceCondition α β γ ∧ TwoBlockInequalities α β γ := by
  rw [twoBlockSpectra_zero_left_iff, trace_and_twoBlock_iff_left_zero]
  constructor
  · rintro ⟨_, _, h⟩ j
    rw [h]
    exact congrArg β (Fin.ext (Nat.zero_add j.val).symm)
  · intro h
    refine ⟨hβ, hβ₀, ?_⟩
    funext k
    have hk : Fin.natAdd 0 (Fin.cast (Nat.zero_add r) k) = k := Fin.ext (Nat.zero_add k.val)
    simpa only [hk, Function.comp_apply] using (h (Fin.cast (Nat.zero_add r) k)).symm

end QtSelection.LR.Horn
