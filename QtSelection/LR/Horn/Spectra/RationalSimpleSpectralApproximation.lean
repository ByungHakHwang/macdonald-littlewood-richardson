import QtSelection.LR.Horn.Spectra.RationalSpectralSlices
import QtSelection.LR.Horn.Spectra.Closed

/-!
# Rational approximation of diagonal data and a matrix in its eigenframe

An ordered nonnegative spectrum can be made strictly decreasing by a
small decreasing shift. A Hermitian matrix can be approximated while
holding its eigenvector frame fixed.
-/

noncomputable section

open Filter
open scoped Topology Matrix ComplexOrder

namespace QtSelection.LR.Horn

/-- A neighborhood of an ordered nonnegative list contains a strictly
decreasing nonnegative rational list. -/
theorem exists_rational_strictAnti_spectrum_in_nhds {n : ℕ}
    (a : Fin n → ℝ) (ha : Antitone a) (ha₀ : ∀ i, 0 ≤ a i)
    {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 a) :
    ∃ b : Fin n → ℚ, StrictAnti b ∧ (∀ i, 0 ≤ b i) ∧ (fun i ↦ (b i : ℝ)) ∈ U := by
  obtain ⟨V, hVU, hV, haV⟩ := mem_nhds_iff.mp hU
  let f (t : ℝ) (i : Fin n) := a i + t * ((n : ℝ) - i.val)
  have hCont : Continuous f := continuous_pi fun i ↦
    continuous_const.add (continuous_id.mul continuous_const)
  have h0 : f 0 = a := by funext i; simp [f]
  have hNear : f ⁻¹' V ∈ 𝓝 (0 : ℝ) := hCont.continuousAt (h0 ▸ hV.mem_nhds haV)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have htV : f t ∈ V := hBall (by
    change dist t 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hε)
  have hStrict : StrictAnti (f t) := by
    intro i j hij
    have hReal : (i.val : ℝ) < j.val := by exact_mod_cast hij
    exact add_lt_add_of_le_of_lt (ha hij.le)
      (mul_lt_mul_of_pos_left (sub_lt_sub_left hReal (n : ℝ)) ht)
  have hNonneg (i : Fin n) : 0 ≤ f t i :=
    add_nonneg (ha₀ i) (mul_nonneg ht.le (sub_nonneg.mpr (by exact_mod_cast i.isLt.le)))
  obtain ⟨δ, hδ, hBallV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds htV)
  obtain ⟨b, _, hbStrict, hb₀, _, hbDist⟩ := exists_rational_spectrum_close (f t) hδ
  exact ⟨b, fun i j hij ↦ hbStrict j i (hStrict hij), fun i ↦ hb₀ i (hNonneg i),
    hVU (hBallV hbDist)⟩

/-- A positive semidefinite matrix in an arbitrary neighborhood can
be given rational spectrum by a perturbation within its eigenframe. -/
theorem exists_rational_conjugateSpectrum_in_nhds {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.PosSemidef)
    {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : U ∈ 𝓝 B) :
    ∃ b : Fin n → ℚ, Antitone b ∧ (∀ i, 0 ≤ b i) ∧
      conjugateSpectrum (fun i ↦ (b i : ℝ)) hB.isHermitian.eigenvectorUnitary ∈ U := by
  let f := fun a : Fin n → ℝ ↦ conjugateSpectrum a hB.isHermitian.eigenvectorUnitary
  have hCont : Continuous f := continuous_conjugateSpectrum continuous_id continuous_const
  have h0 : B = f (sortedSpectrum hB.isHermitian) := matrix_eq_conjugateSpectrum hB.isHermitian rfl
  have hNear : f ⁻¹' U ∈ 𝓝 (sortedSpectrum hB.isHermitian) :=
    hCont.continuousAt (h0 ▸ hU)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  obtain ⟨b, hbOrder, _, hb₀, _, hbDist⟩ :=
    exists_rational_spectrum_close (sortedSpectrum hB.isHermitian) hε
  exact ⟨b, fun i j hij ↦ hbOrder j i (sortedSpectrum_antitone hB.isHermitian hij),
    fun i ↦ hb₀ i ((posSemidef_iff_sortedSpectrum_nonneg hB.isHermitian).mp hB i), hBall hbDist⟩

end QtSelection.LR.Horn
