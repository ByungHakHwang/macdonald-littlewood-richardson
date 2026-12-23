import QtSelection.LR.Horn.Spectra.GeometricHornSingleton
import QtSelection.LR.Horn.Spectra.TwoBlockGeometricCriterion

/-!
# The geometric two-block criterion with an empty input

When one list is empty, the singleton geometric tests bound each output
eigenvalue above by the matching eigenvalue of the other list. Trace
equality makes all these inequalities equalities.
-/

noncomputable section

namespace QtSelection.LR.Horn

private theorem eq_of_sum_eq_of_le_if_large {n : ℕ} {x y : Fin n → ℝ}
    (hSum : (∑ i, x i) = ∑ i, y i) (hLe : 1 < n → ∀ i, x i ≤ y i) : x = y := by
  by_cases hn : 1 < n
  · have h := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
      hLe hn i)).mp hSum
    exact funext fun i ↦ h i (Finset.mem_univ i)
  · funext i
    have hAll : (Finset.univ : Finset (Fin n)) = {i} := by
      ext j
      have hi := i.isLt
      have hj := j.isLt
      have h : j = i := Fin.ext (by omega)
      simp [h]
    rw [hAll, Finset.sum_singleton, Finset.sum_singleton] at hSum
    exact hSum

private theorem twoBlockSpectra_of_geometric_zero_right {n : ℕ}
    {α : Fin n → ℝ} {β : Fin 0 → ℝ} {γ : Fin (n+0) → ℝ}
    (hα : Antitone α) (hα₀ : ∀ i, 0 ≤ α i) (hTrace : TraceCondition α β γ)
    (hTests : TraceUpperTests (geometricHornTests (n+0)) α β γ) : TwoBlockSpectra α β γ := by
  apply (twoBlockSpectra_zero_right_iff α β γ).mpr
  refine ⟨hα, hα₀, eq_of_sum_eq_of_le_if_large ?_ ?_⟩
  · unfold TraceCondition at hTrace
    simpa using hTrace.symm
  · intro hn i
    let _ : NeZero n := ⟨by omega⟩
    have hw := geometricHornIndices_singleton_zero_right hn i
    have h := hTests ({i}, {0}, {i}) hw
    simpa [TraceUpperTest.output, TraceUpperTest.bound, padSpectrum] using h

private theorem twoBlockSpectra_of_geometric_zero_left {n : ℕ}
    {α : Fin 0 → ℝ} {β : Fin n → ℝ} {γ : Fin (0+n) → ℝ}
    (hβ : Antitone β) (hβ₀ : ∀ i, 0 ≤ β i) (hTrace : TraceCondition α β γ)
    (hTests : TraceUpperTests (geometricHornTests (0+n)) α β γ) : TwoBlockSpectra α β γ := by
  apply (twoBlockSpectra_zero_left_iff α β γ).mpr
  refine ⟨hβ, hβ₀, ?_⟩
  have hPad : padSpectrum (n := 0+n) β = β ∘ Fin.cast (Nat.zero_add n) := by
    funext i
    have hi : i.val < n := by simpa using i.isLt
    simp only [Function.comp_apply, padSpectrum, dite_eq_left hi]
    rfl
  rw [← hPad]
  apply eq_of_sum_eq_of_le_if_large
  · rw [sum_padSpectrum (Nat.le_add_left n 0)]
    unfold TraceCondition at hTrace
    simpa using hTrace.symm
  · intro hn i
    let _ : NeZero (0+n) := ⟨by omega⟩
    have hw := geometricHornIndices_singleton_zero_left hn i
    have h := hTests ({0}, {i}, {i}) hw
    simpa [TraceUpperTest.output, TraceUpperTest.bound, padSpectrum] using h

/-- Two-block realizability is equivalent to trace equality and all
proper geometric Horn tests, in arbitrary input lengths. -/
theorem twoBlockSpectra_iff_trace_and_geometricHornTests {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁+r₂) → ℝ}
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ j, 0 ≤ β j) (hγ₀ : ∀ k, 0 ≤ γ k) :
    TwoBlockSpectra α β γ ↔ TraceCondition α β γ ∧ TraceUpperTests (geometricHornTests (r₁+r₂)) α β γ := by
  refine ⟨fun h ↦ ⟨twoBlockSpectra_trace h, h.geometricHornTests⟩, ?_⟩
  rintro ⟨hTrace, hTests⟩
  by_cases h₁ : r₁ = 0
  · subst r₁
    exact twoBlockSpectra_of_geometric_zero_left hβ hβ₀ hTrace hTests
  by_cases h₂ : r₂ = 0
  · subst r₂
    exact twoBlockSpectra_of_geometric_zero_right hα hα₀ hTrace hTests
  exact (twoBlockSpectra_iff_trace_and_geometricHornTests_of_pos (Nat.pos_of_ne_zero h₁)
    (Nat.pos_of_ne_zero h₂) hα hβ hγ hα₀ hβ₀ hγ₀).mpr ⟨hTrace, hTests⟩

end QtSelection.LR.Horn
