import QtSelection.LR.Horn.SpectralHiveBridge

/-!
# Minimal bounded integral hypotheses for spectral–hive equivalence

Approximating a positive hive by a rational hive preserves its equal
vertices. In particular, entries of the boundary which vanish under
the height caps remain zero when taking integral approximating rays.
-/

noncomputable section

open Set

namespace QtSelection.LR.Horn

open QtSelection.LR.Cone

variable {r₁ r₂ : ℕ}

/-- PSD realization at the two input heights for integral LR boundaries. -/
def TwoBlockIntegralSpectralRealization (r₁ r₂ : ℕ) : Prop :=
  ∀ (D E F : YoungDiagram), D.colLen 0 ≤ r₁ → E.colLen 0 ≤ r₂ → F.colLen 0 ≤ r₁+r₂ →
    0 < coefficient D E F →
    TwoBlockSpectra (diagramSpectrum (n := r₁) D) (diagramSpectrum (n := r₂) E) (diagramSpectrum F)

/-- The positive hive cone on padded boundary lists is contained in the
two-block PSD spectral cone. -/
def TwoBlockHiveToSpectral (r₁ r₂ : ℕ) : Prop :=
  ∀ (a : Fin r₁ → ℝ) (b : Fin r₂ → ℝ) (c : Fin (r₁+r₂) → ℝ),
    (padSpectrum a, padSpectrum b, c) ∈ positiveBoundary (r₁+r₂) → TwoBlockSpectra a b c

theorem twoBlockIntegralSpectralRealization_of_integralHorn
    (h : IntegralHornRealization (r₁+r₂)) : TwoBlockIntegralSpectralRealization r₁ r₂ := by
  intro D E F hD hE hF hCoeff
  apply (twoBlockSpectra_iff_hermitian (diagramSpectrum_nonneg D) (diagramSpectrum_nonneg E)).mpr
  rw [padSpectrum_diagramSpectrum hD, padSpectrum_diagramSpectrum hE]
  exact h D E F (hD.trans (Nat.le_add_right _ _)) (hE.trans (Nat.le_add_left _ _)) hF hCoeff

private theorem height_le_of_zero_scaled_spectrum {n r : ℕ} {D : YoungDiagram} {t : ℝ}
    (hD : D.colLen 0 ≤ n) (ht : t ≠ 0)
    (hZero : ∀ i : Fin n, r ≤ i.val → t * diagramSpectrum D i = 0) : D.colLen 0 ≤ r := by
  by_contra! hR
  let i : Fin n := ⟨r, hR.trans_le hD⟩
  have h := (mul_eq_zero.mp (hZero i le_rfl)).resolve_left ht
  have hP : 0 < D.rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hR)
  exact (Nat.cast_pos.mpr hP : 0 < (D.rowLen r : ℝ)).ne' h

private theorem positiveBoundary_approx_padded_spectral (hInt : TwoBlockIntegralSpectralRealization r₁ r₂)
    (a : Fin r₁ → ℝ) (b : Fin r₂ → ℝ) (c : Fin (r₁+r₂) → ℝ)
    (hv : (padSpectrum a, padSpectrum b, c) ∈ positiveBoundary (r₁+r₂)) :
    HermitianSpectra (padSpectrum a) (padSpectrum b) c := by
  let n := r₁+r₂
  let v : HiveBoundary n ℝ := (padSpectrum a, padSpectrum b, c)
  let S : Set (HiveBoundary n ℝ) := {w | HermitianSpectra w.1 w.2.1 w.2.2}
  change v ∈ S
  have hS : IsClosed S := isClosed_hermitianSpectra n
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq, hDist, hZeroL, hZeroR, _⟩ := exists_rationalBoundary_close_preserving_zeros hv hε
  refine ⟨rationalBoundaryCast q, ?_, hDist⟩
  have hRay : rationalBoundaryCast q ∈ coefficientRays n := by
    rw [coefficientRays_eq_integralBoundaryRays]
    exact rationalBoundaryCast_mem_integralBoundaryRays hq
  obtain ⟨D, E, F, t, hD, hE, hF, hCoeff, ht, he⟩ := hRay
  by_cases ht0 : t = 0
  · have hq0 : rationalBoundaryCast q = 0 := by rw [← he, ht0, zero_smul]
    rw [hq0]
    change HermitianSpectra (fun _ : Fin n ↦ 0) (fun _ : Fin n ↦ 0) (fun _ : Fin n ↦ 0)
    exact hermitianSpectra_zero_right_iff.mpr ⟨antitone_const, rfl⟩
  have hL : D.colLen 0 ≤ r₁ := height_le_of_zero_scaled_spectrum hD ht0 (fun i hi ↦ by
    have hEq := congrArg (fun w : HiveBoundary n ℝ ↦ w.1 i) he
    change t * diagramSpectrum D i = (q.1 i : ℝ) at hEq
    have h0 : padSpectrum a i = 0 := by simp [padSpectrum, Nat.not_lt.mpr hi]
    rw [hEq, hZeroL i h0, Rat.cast_zero])
  have hR : E.colLen 0 ≤ r₂ := height_le_of_zero_scaled_spectrum hE ht0 (fun i hi ↦ by
    have hEq := congrArg (fun w : HiveBoundary n ℝ ↦ w.2.1 i) he
    change t * diagramSpectrum E i = (q.2.1 i : ℝ) at hEq
    have h0 : padSpectrum b i = 0 := by simp [padSpectrum, Nat.not_lt.mpr hi]
    rw [hEq, hZeroR i h0, Rat.cast_zero])
  have h := hermitianSpectra_of_twoBlockSpectra (hInt D E F hL hR hF hCoeff)
  rw [padSpectrum_diagramSpectrum hL, padSpectrum_diagramSpectrum hR] at h
  rw [← he]
  exact hermitianSpectra_smul h ht

/-- The reverse real inclusion is equivalent to integral realization at
the same two heights. -/
theorem twoBlockHiveToSpectral_iff_integralSpectralRealization :
    TwoBlockHiveToSpectral r₁ r₂ ↔ TwoBlockIntegralSpectralRealization r₁ r₂ := by
  constructor
  · intro h D E F hD hE hF hCoeff
    exact h _ _ _ ((paddedDiagramSpectra_mem_positiveBoundary_iff hD hE hF).mpr hCoeff)
  · intro h a b c hv
    obtain ⟨_, ha₀, hb₀⟩ := mem_positiveBoundary_iff.mp hv
    have hA (i : Fin r₁) : 0 ≤ a i := by
      simpa [padSpectrum, i.isLt] using ha₀ (Fin.castLE (Nat.le_add_right r₁ r₂) i)
    have hB (j : Fin r₂) : 0 ≤ b j := by
      simpa [padSpectrum, j.isLt] using hb₀ (Fin.castLE (Nat.le_add_left r₂ r₁) j)
    exact (twoBlockSpectra_iff_hermitian hA hB).mpr (positiveBoundary_approx_padded_spectral h a b c hv)

/-- After the top-degree Schubert comparison, the two directions of the
real equivalence are exactly the two bounded integral implications. -/
theorem twoBlockSpectralHiveEquivalence_iff_integral
    (hLR : TopDegreeSchubertLR (r₁+r₂)) :
    TwoBlockSpectralToHive r₁ r₂ ∧ TwoBlockHiveToSpectral r₁ r₂ ↔
      TwoBlockIntegralSpectralNecessity r₁ r₂ ∧ TwoBlockIntegralSpectralRealization r₁ r₂ :=
  and_congr (twoBlockSpectralToHive_iff_integralSpectralNecessity hLR)
    twoBlockHiveToSpectral_iff_integralSpectralRealization

end QtSelection.LR.Horn
