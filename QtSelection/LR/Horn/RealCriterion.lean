import QtSelection.LR.Horn.ClosedInequalities
import QtSelection.LR.Horn.Criterion
import QtSelection.LR.Horn.RationalDensity

/-!
# The real two-block criterion

Rational lists that satisfy the two-block tests have spectral realizations
under the stated classical and integral hypotheses. Closedness of the padded
classical inequalities passes those tests to the real limit. The cases with
an empty input block are proved directly in `Criterion`.
-/

namespace QtSelection.LR.Horn

/-- Trace and the two-block inequalities imply the classical tests on the padded lists,
under the classical Horn and bounded-length LR hypotheses. -/
theorem paddedClassical_of_twoBlock {r₁ r₂ : ℕ} {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ}
    {γ : Fin (r₁ + r₂) → ℝ} (hHorn : ClassicalHornCriterion (r₁ + r₂))
    (hIntegral : IntegralHornRealization (r₁ + r₂)) (hRessayre : RessayreSufficiency r₁ r₂)
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ i, 0 ≤ β i) (hγ₀ : ∀ i, 0 ≤ γ i)
    (hTrace : TraceCondition α β γ) (hTests : TwoBlockInequalities α β γ) :
    ClassicalInequalities (padSpectrum α) (padSpectrum β) γ := by
  refine (trace_and_paddedClassical_of_approx (fun ε hε ↦ ?_)).2
  obtain ⟨a, b, c, ⟨ha, hb, hc⟩, ⟨ha₀, hb₀, hc₀⟩, hTrace', hTests', hca, hcb, hcc⟩ :=
    exists_rational_twoBlock_close hα hβ hγ hα₀ hβ₀ hγ₀ hTrace hTests hε
  let a' : Fin r₁ → ℝ := fun i ↦ a i
  let b' : Fin r₂ → ℝ := fun j ↦ b j
  let c' : Fin (r₁ + r₂) → ℝ := fun k ↦ c k
  have ha' : Antitone a' := fun _ _ hij ↦ Rat.cast_le.mpr (ha hij)
  have hb' : Antitone b' := fun _ _ hij ↦ Rat.cast_le.mpr (hb hij)
  have hc' : Antitone c' := fun _ _ hij ↦ Rat.cast_le.mpr (hc hij)
  have ha₀' : ∀ i, 0 ≤ a' i := fun i ↦ Rat.cast_nonneg.mpr (ha₀ i)
  have hb₀' : ∀ j, 0 ≤ b' j := fun j ↦ Rat.cast_nonneg.mpr (hb₀ j)
  have hSpectra := twoBlockSpectra_of_rational hIntegral hRessayre ha hb hc ha₀ hb₀ hc₀ hTrace' hTests'
  have hClassical := (hHorn (padSpectrum a') (padSpectrum b') c'
    (padSpectrum_antitone a' ha' ha₀') (padSpectrum_antitone b' hb' hb₀') hc').mp
    (hermitianSpectra_of_twoBlockSpectra hSpectra)
  exact ⟨a', b', c', hTrace', hClassical.2, hca, hcb, hcc⟩

end QtSelection.LR.Horn
