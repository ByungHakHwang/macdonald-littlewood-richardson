import QtSelection.LR.Horn.SpectralHiveBridge
import QtSelection.LR.Horn.Spectra.RationalHermitianSpectra

/-!
# Real spectral necessity from integral asymptotic necessity

Rational nonnegative Hermitian realizations are dense among the real
ones. Clearing denominators and saturation extend the integral
implication to real positive hive boundaries.
-/

noncomputable section

open scoped ComplexOrder

namespace QtSelection.LR.Horn

open QtSelection.LR.Cone

variable {n : ℕ}

private theorem rational_hermitianSpectra_mem_positiveBoundary
    (hInt : IntegralHornAsymptoticNecessity n)
    (a b c : Fin n → ℚ) (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i) (hc₀ : ∀ i, 0 ≤ c i)
    (h : HermitianSpectra (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) (fun i ↦ (c i : ℝ))) :
    ((fun i ↦ (a i : ℝ)), (fun i ↦ (b i : ℝ)), (fun i ↦ (c i : ℝ))) ∈ positiveBoundary n := by
  obtain ⟨d, D, E, F, hd, hD, hE, hF, eD, eE, eF⟩ :=
    exists_diagrams_of_rationalLists a b c ha hb hc ha₀ hb₀ hc₀
  have hScale := hermitianSpectra_smul h (Nat.cast_nonneg (α := ℝ) d)
  rw [← eD, ← eE, ← eF] at hScale
  obtain ⟨k, hk, hCoeff⟩ := hInt D E F hD hE hF hScale
  have hPos := (coefficient_stretch_pos_iff hk D E F).mp hCoeff
  have hBoundary : Hive.realBoundary (Hive.shapeBoundary n D E F) =
      (diagramSpectrum D, diagramSpectrum E, diagramSpectrum F) := by
    ext i <;> simp [Hive.realBoundary, Hive.shapeBoundary, diagramSpectrum]
  have hIn := (coefficient_pos_iff_mem_positiveBoundary hD hE hF).mp hPos
  rw [hBoundary, eD, eE, eF] at hIn
  let v : HiveBoundary n ℝ := ((fun i ↦ (a i : ℝ)), (fun i ↦ (b i : ℝ)), (fun i ↦ (c i : ℝ)))
  change (d : ℝ) • v ∈ positiveBoundary n at hIn
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  simpa only [smul_smul, inv_mul_cancel₀ hd'.ne', one_smul] using
    smul_mem_positiveBoundary (inv_nonneg.mpr hd'.le) hIn

/-- Integral asymptotic necessity gives real hive necessity for every
positive semidefinite Hermitian realization. -/
theorem hermitianSpectra_mem_positiveBoundary_of_integralAsymptotic
    (hInt : IntegralHornAsymptoticNecessity n) {a b c : Fin n → ℝ}
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i) (h : HermitianSpectra a b c) :
    (a, b, c) ∈ positiveBoundary n := by
  obtain ⟨A, B, hA, hB, rfl, rfl, rfl⟩ := h
  have hA' : A.PosSemidef := (posSemidef_iff_sortedSpectrum_nonneg hA).mpr ha₀
  have hB' : B.PosSemidef := (posSemidef_iff_sortedSpectrum_nonneg hB).mpr hb₀
  rw [← (isClosed_positiveBoundary n).closure_eq, mem_closure_iff]
  intro U hU hMem
  obtain ⟨a, b, c, ha, hb, hc, ha₀, hb₀, hc₀, hReal, hNear⟩ :=
    exists_rational_hermitianSpectra_in_open_of_posSemidef hA' hB' hU hMem
  exact ⟨_, hNear, rational_hermitianSpectra_mem_positiveBoundary hInt a b c ha hb hc ha₀ hb₀ hc₀ hReal⟩

/-- The two-block spectral-to-hive direction follows from integral
asymptotic necessity at the full rank. -/
theorem twoBlockSpectralToHive_of_integralAsymptotic {r₁ r₂ : ℕ}
    (hInt : IntegralHornAsymptoticNecessity (r₁ + r₂)) :
    TwoBlockSpectralToHive r₁ r₂ := by
  intro a b c _ _ _ h
  obtain ⟨ha₀, hb₀, _⟩ := twoBlockSpectra_nonnegative h
  exact hermitianSpectra_mem_positiveBoundary_of_integralAsymptotic hInt (padSpectrum_nonneg a ha₀)
    (padSpectrum_nonneg b hb₀) (hermitianSpectra_of_twoBlockSpectra h)

end QtSelection.LR.Horn
