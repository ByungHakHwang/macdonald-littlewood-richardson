import QtSelection.LR.Cone.Support
import QtSelection.LR.Horn.RationalDensity
import QtSelection.LR.Horn.Spectra.SchubertTopDegreeBridge

/-!
# The integral boundary comparison behind spectral and hive cones

The Schubert comparison governs the tests for a spectral realization.
A separate implication concerns the diagrams of the realized boundary
itself. A positive dilation suffices for that implication by saturation.
-/

noncomputable section

open Set

namespace QtSelection.LR.Horn

open QtSelection.LR.Cone

variable {n r₁ r₂ : ℕ}

/-- The asymptotic integral implication in the additive eigenvalue problem. -/
def IntegralHornAsymptoticNecessity (n : ℕ) : Prop :=
  ∀ (D E F : YoungDiagram), D.colLen 0 ≤ n → E.colLen 0 ≤ n → F.colLen 0 ≤ n →
    HermitianSpectra (diagramSpectrum (n := n) D) (diagramSpectrum E) (diagramSpectrum F) →
    ∃ d : ℕ, 0 < d ∧ 0 < coefficient (QtSelection.stretch d D) (QtSelection.stretch d E) (QtSelection.stretch d F)

/-- The boundary implication needed only at the given two input heights. -/
def TwoBlockIntegralSpectralNecessity (r₁ r₂ : ℕ) : Prop :=
  ∀ (D E F : YoungDiagram), D.colLen 0 ≤ r₁ → E.colLen 0 ≤ r₂ → F.colLen 0 ≤ r₁+r₂ →
    TwoBlockSpectra (diagramSpectrum (n := r₁) D) (diagramSpectrum (n := r₂) E) (diagramSpectrum F) →
    0 < coefficient D E F

/-- The real padded spectral cone is contained in the positive hive cone. -/
def TwoBlockSpectralToHive (r₁ r₂ : ℕ) : Prop :=
  ∀ (a : Fin r₁ → ℝ) (b : Fin r₂ → ℝ) (c : Fin (r₁+r₂) → ℝ),
    Antitone a → Antitone b → Antitone c → TwoBlockSpectra a b c →
    (padSpectrum a, padSpectrum b, c) ∈ positiveBoundary (r₁+r₂)

theorem twoBlockIntegralSpectralNecessity_of_asymptotic
    (h : IntegralHornAsymptoticNecessity (r₁+r₂)) : TwoBlockIntegralSpectralNecessity r₁ r₂ := by
  intro D E F hD hE hF hSpec
  have hHerm := hermitianSpectra_of_twoBlockSpectra hSpec
  rw [padSpectrum_diagramSpectrum hD, padSpectrum_diagramSpectrum hE] at hHerm
  obtain ⟨d, hd, hCoeff⟩ := h D E F (hD.trans (Nat.le_add_right _ _)) (hE.trans (Nat.le_add_left _ _)) hF hHerm
  exact (coefficient_stretch_pos_iff hd D E F).mp hCoeff

private theorem realShapeBoundary_eq_spectra (D E F : YoungDiagram) :
    Hive.realBoundary (Hive.shapeBoundary n D E F) = (diagramSpectrum D, diagramSpectrum E, diagramSpectrum F) := by
  ext i <;> simp [Hive.realBoundary, Hive.shapeBoundary, diagramSpectrum]

/-- The padded diagram boundary is a positive real hive boundary exactly
when its Littlewood–Richardson coefficient is positive. -/
theorem paddedDiagramSpectra_mem_positiveBoundary_iff
    {D E F : YoungDiagram} (hD : D.colLen 0 ≤ r₁) (hE : E.colLen 0 ≤ r₂) (hF : F.colLen 0 ≤ r₁+r₂) :
    (padSpectrum (diagramSpectrum (n := r₁) D), padSpectrum (diagramSpectrum (n := r₂) E), diagramSpectrum F) ∈
      positiveBoundary (r₁+r₂) ↔ 0 < coefficient D E F := by
  rw [padSpectrum_diagramSpectrum hD, padSpectrum_diagramSpectrum hE, ← realShapeBoundary_eq_spectra]
  exact (coefficient_pos_iff_mem_positiveBoundary (hD.trans (Nat.le_add_right _ _))
    (hE.trans (Nat.le_add_left _ _)) hF).symm

theorem twoBlockIntegralSpectralNecessity_of_spectralToHive
    (h : TwoBlockSpectralToHive r₁ r₂) : TwoBlockIntegralSpectralNecessity r₁ r₂ := by
  intro D E F hD hE hF hSpe
  exact (paddedDiagramSpectra_mem_positiveBoundary_iff hD hE hF).mp
    (h _ _ _ (diagramSpectrum_antitone D) (diagramSpectrum_antitone E) (diagramSpectrum_antitone F) hSpe)

private theorem padSpectrum_scale {g : ℕ} (t : ℝ) (a : Fin g → ℝ) :
    padSpectrum (n := n) (fun i ↦ t * a i) = fun i ↦ t * padSpectrum a i := by
  funext i
  unfold padSpectrum
  split <;> simp

private theorem dist_padSpectrum_lt {g : ℕ} {a b : Fin g → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i, |a i - b i| < ε) : dist (padSpectrum (n := n) a) (padSpectrum b) < ε := by
  apply (dist_pi_lt_iff hε).mpr
  intro i
  rw [Real.dist_eq]
  unfold padSpectrum
  split
  · exact h _
  · simpa only [sub_self, abs_zero]

private theorem dist_triple_lt {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {a a' : α} {b b' : β} {c c' : γ} {ε : ℝ}
    (ha : dist a a' < ε) (hb : dist b b' < ε) (hc : dist c c' < ε) :
    dist (a, b, c) (a', b', c') < ε :=
  max_lt ha (max_lt hb hc)

private theorem rational_mem_positiveBoundary_of_spectralNecessity
    (hInt : TwoBlockIntegralSpectralNecessity r₁ r₂)
    {a : Fin r₁ → ℚ} {b : Fin r₂ → ℚ} {c : Fin (r₁+r₂) → ℚ}
    (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ j, 0 ≤ b j) (hc₀ : ∀ k, 0 ≤ c k)
    (hSpe : TwoBlockSpectra (fun i ↦ (a i : ℝ)) (fun j ↦ (b j : ℝ)) (fun k ↦ (c k : ℝ))) :
    (padSpectrum (fun i ↦ (a i : ℝ)), padSpectrum (fun j ↦ (b j : ℝ)), fun k ↦ (c k : ℝ)) ∈
      positiveBoundary (r₁+r₂) := by
  obtain ⟨d, D, E, F, hd, hD, hE, hF, eD, eE, eF⟩ :=
    exists_diagrams_of_rationalSpectra a b c ha hb hc ha₀ hb₀ hc₀
  have hScale := twoBlockSpectra_smul hSpe (Nat.cast_nonneg (α := ℝ) d)
  rw [← eD, ← eE, ← eF] at hScale
  have hB := (paddedDiagramSpectra_mem_positiveBoundary_iff hD hE hF).mpr (hInt D E F hD hE hF hScale)
  rw [eD, eE, eF, padSpectrum_scale, padSpectrum_scale] at hB
  let v : HiveBoundary (r₁+r₂) ℝ := (padSpectrum (fun i ↦ (a i : ℝ)), padSpectrum (fun j ↦ (b j : ℝ)), fun k ↦ (c k : ℝ))
  change (d : ℝ) • v ∈ positiveBoundary (r₁+r₂) at hB
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  simpa only [smul_smul, inv_mul_cancel₀ hd'.ne', one_smul] using
    smul_mem_positiveBoundary (inv_nonneg.mpr hd'.le) hB

/-- When the spectral cone has the finite Horn presentation, its inclusion
in the hive cone is equivalent to the integral boundary implication. -/
theorem twoBlockSpectralToHive_iff_integralSpectralNecessity
    (hLR : TopDegreeSchubertLR (r₁+r₂)) :
    TwoBlockSpectralToHive r₁ r₂ ↔ TwoBlockIntegralSpectralNecessity r₁ r₂ := by
  refine ⟨twoBlockIntegralSpectralNecessity_of_spectralToHive, ?_⟩
  intro hInt a b c ha hb hc hSpe
  obtain ⟨ha₀, hb₀, hc₀⟩ := twoBlockSpectra_nonnegative hSpe
  obtain ⟨hTr, hTests⟩ := (twoBlockSpectra_iff_trace_and_inequalities_of_topDegreeSchubertLR
    hLR ha hb hc ha₀ hb₀ hc₀).mp hSpe
  rw [← (isClosed_positiveBoundary (r₁+r₂)).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a', b', c', ⟨ha', hb', hc'⟩, ⟨ha₀', hb₀', hc₀'⟩, hTr', hTests', hA, hB, hC⟩ :=
    exists_rational_twoBlock_close ha hb hc ha₀ hb₀ hc₀ hTr hTests hε
  have hS' := (twoBlockSpectra_iff_trace_and_inequalities_of_topDegreeSchubertLR hLR
    (fun _ _ hij ↦ Rat.cast_le.mpr (ha' hij)) (fun _ _ hij ↦ Rat.cast_le.mpr (hb' hij))
    (fun _ _ hij ↦ Rat.cast_le.mpr (hc' hij)) (fun i ↦ Rat.cast_nonneg.mpr (ha₀' i))
    (fun j ↦ Rat.cast_nonneg.mpr (hb₀' j)) (fun k ↦ Rat.cast_nonneg.mpr (hc₀' k))).mpr ⟨hTr', hTests'⟩
  refine ⟨_, rational_mem_positiveBoundary_of_spectralNecessity hInt ha' hb' hc' ha₀' hb₀' hc₀' hS', ?_⟩
  rw [dist_comm]
  exact dist_triple_lt (dist_padSpectrum_lt hε hA) (dist_padSpectrum_lt hε hB)
    ((dist_pi_lt_iff hε).mpr fun k ↦ (Real.dist_eq _ _).trans_lt (hC k))

/-- Integral realization of positive LR coefficients realizes every real
positive hive boundary as additive Hermitian spectra. -/
theorem hermitianSpectra_of_mem_positiveBoundary (h : IntegralHornRealization n)
    {v : HiveBoundary n ℝ} (hv : v ∈ positiveBoundary n) : HermitianSpectra v.1 v.2.1 v.2.2 := by
  let S : Set (HiveBoundary n ℝ) := {x | HermitianSpectra x.1 x.2.1 x.2.2}
  have hRay : coefficientRays n ⊆ S := by
    rintro _ ⟨D, E, F, t, hD, hE, hF, hc, ht, rfl⟩
    rw [realShapeBoundary_eq_spectra]
    exact hermitianSpectra_smul (h D E F hD hE hF hc) ht
  have hIn := closure_minimal hRay (isClosed_hermitianSpectra n)
  rw [closure_coefficientRays] at hIn
  exact hIn hv

end QtSelection.LR.Horn
