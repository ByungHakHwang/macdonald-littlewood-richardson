import QtSelection.LR.Horn.Spectra.SchubertPieriIntersectionFormula
import QtSelection.LR.Horn.Spectra.IntegralSpectralTableau

/-!
# The two-block Horn and Ressayre criteria in every rank

The actual top-degree Schubert count identifies the wall coefficients.
Together with the integral spectral-tableau implication, it gives
the real spectral criteria and integral Ressayre sufficiency.
-/

namespace QtSelection.LR.Horn

/-- Positive Littlewood–Richardson coefficients detect the actual
top-degree Schubert intersections in every ambient dimension. -/
theorem topDegreeSchubertLR (n : ℕ) : TopDegreeSchubertLR n :=
  topDegreeSchubertLR_of_intersectionFormula (topDegreeSchubertIntersectionFormula n)

variable {r₁ r₂ : ℕ} {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁+r₂) → ℝ}

/-- The trace condition and the two-block Horn inequalities characterize the
actual two-block spectra in every rank. -/
theorem twoBlockSpectra_iff_trace_and_inequalities_unconditional
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ i, 0 ≤ β i) (hγ₀ : ∀ i, 0 ≤ γ i) :
    TwoBlockSpectra α β γ ↔ TraceCondition α β γ ∧ TwoBlockInequalities α β γ :=
  twoBlockSpectra_iff_trace_and_inequalities_of_topDegreeSchubertLR
    (topDegreeSchubertLR (r₁+r₂)) hα hβ hγ hα₀ hβ₀ hγ₀

/-- The trace, interlacing, and multiplicity-one inequalities also
characterize the actual two-block spectra. -/
theorem twoBlockSpectra_iff_ressayre
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ i, 0 ≤ β i) (hγ₀ : ∀ i, 0 ≤ γ i) :
    TwoBlockSpectra α β γ ↔ TraceCondition α β γ ∧ RessayreInterlacing α β γ ∧ RessayreInequalities α β γ := by
  constructor
  · intro h
    obtain ⟨ht,hI⟩ := (twoBlockSpectra_iff_trace_and_inequalities_unconditional hα hβ hγ hα₀ hβ₀ hγ₀).mp h
    exact ⟨ht,ressayreInterlacing_of_twoBlockSpectra h,ressayreInequalities_of_twoBlock ht hI⟩
  · rintro ⟨ht,hi,hR⟩
    exact twoBlockSpectra_of_ressayre_of_intersectionFormula
      (topDegreeSchubertIntersectionFormula (r₁+r₂)) hα hβ hγ hα₀ hβ₀ hγ₀ ht hi hR

/-- The two-block Ressayre tests suffice for positivity on every
bounded integral diagram triple. -/
theorem ressayreSufficiency (r₁ r₂ : ℕ) : RessayreSufficiency r₁ r₂ :=
  ressayreSufficiency_of_intersectionFormula (topDegreeSchubertIntersectionFormula (r₁+r₂))

end QtSelection.LR.Horn
