import QtSelection.LR.Horn.Spectra.Closed
import QtSelection.LR.Horn.Spectra.OrbitNeighborhood

/-!
# Local realization of ordered spectra

The eigenbasis of the sum transfers local matrix realization to the ordered
trace slice of its output spectra. The input spectra remain fixed.
-/

noncomputable section

open scoped Matrix Topology ComplexOrder
open Filter

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem trace_re_conjugateSpectrum (s : Fin n → ℝ) (U : unitary (Square n)) :
    (conjugateSpectrum s U).trace.re = ∑ i, s i := by
  rw [conjugateSpectrum, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact Equiv.sum_comp (spectrumIndex n).symm s

/-- An irreducible Hermitian realization is locally open in its ordered output trace
slice, with the two input spectra fixed. -/
theorem eventually_hermitianSpectra_of_traceless_commutant {A B : Square n}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hComm : ∀ T : tracelessHermitian n, Commute T.val A → Commute T.val B → T = 0) :
    ∀ᶠ s in 𝓝[{s | TraceCondition (sortedSpectrum hA) (sortedSpectrum hB) s}]
        (sortedSpectrum (hA.add hB)),
      Antitone s → HermitianSpectra (sortedSpectrum hA) (sortedSpectrum hB) s := by
  let C := A + B
  let hC : C.IsHermitian := hA.add hB
  let S : Set (Fin n → ℝ) := {s | TraceCondition (sortedSpectrum hA) (sortedSpectrum hB) s}
  have hCTrace : sortedSpectrum hC ∈ S :=
    hermitianSpectra_trace ⟨A, B, hA, hB, rfl, rfl, rfl⟩
  let s₀ : S := ⟨sortedSpectrum hC, hCTrace⟩
  change ∀ᶠ s in 𝓝[S] s₀.val, _
  rw [← map_nhds_subtype_val s₀, Filter.eventually_map]
  have hMem (s : S) : conjugateSpectrum s.val hC.eigenvectorUnitary - C ∈ tracelessHermitian n := by
    apply mem_tracelessHermitian.mpr
    refine ⟨(conjugateSpectrum_isHermitian s.val _).sub hC, ?_⟩
    rw [Matrix.trace_sub, Complex.sub_re, trace_re_conjugateSpectrum,
      trace_re_eq_sum_sortedSpectrum hC]
    exact sub_eq_zero.mpr (s.prop.symm.trans hCTrace)
  let H : S → tracelessHermitian n :=
    fun s ↦ ⟨conjugateSpectrum s.val hC.eigenvectorUnitary - C, hMem s⟩
  have hContinuous : Continuous H :=
    ((continuous_conjugateSpectrum continuous_subtype_val
      (continuous_const (y := hC.eigenvectorUnitary))).sub continuous_const).subtype_mk hMem
  have hH₀ : H s₀ = 0 := by
    apply Subtype.ext
    change conjugateSpectrum (sortedSpectrum hC) hC.eigenvectorUnitary - C = 0
    rw [← matrix_eq_conjugateSpectrum hC rfl, sub_self]
  have ht := hContinuous.continuousAt (x := s₀)
  rw [ContinuousAt, hH₀] at ht
  filter_upwards [ht (eventually_add_eq_unitary_conjugates_of_traceless_commutant hA hB hComm)]
    with s hs hSorted
  obtain ⟨U, V, hSum⟩ := hs
  let hUA := isHermitian_unitary_conjugate hA U
  let hVB := isHermitian_unitary_conjugate hB V
  refine ⟨_, _, hUA, hVB, sortedSpectrum_unitary_conjugate hA U,
    sortedSpectrum_unitary_conjugate hB V, ?_⟩
  have hEq : _ + _ = conjugateSpectrum s.val hC.eigenvectorUnitary := hSum.trans (by
    change C + (conjugateSpectrum s.val hC.eigenvectorUnitary - C) = _
    abel)
  exact (sortedSpectrum_congr hEq (hUA.add hVB) _).trans
    (sortedSpectrum_conjugateSpectrum _ hSorted _)

/-- The same local openness holds for the actual PSD two-block realization. -/
theorem eventually_twoBlockSpectra_of_traceless_commutant {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ}
    {A B : Square (r₁ + r₂)} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hα : sortedSpectrum hA.isHermitian = padSpectrum α)
    (hβ : sortedSpectrum hB.isHermitian = padSpectrum β)
    (hComm : ∀ T : tracelessHermitian (r₁ + r₂), Commute T.val A → Commute T.val B → T = 0) :
    ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] (sortedSpectrum (hA.add hB).isHermitian),
      Antitone s → TwoBlockSpectra α β s := by
  have hPosA := (posSemidef_iff_sortedSpectrum_nonneg hA.isHermitian).mp hA
  have hPosB := (posSemidef_iff_sortedSpectrum_nonneg hB.isHermitian).mp hB
  rw [hα] at hPosA
  rw [hβ] at hPosB
  have hα' (i : Fin r₁) : 0 ≤ α i := by
    simpa only [padSpectrum_castAdd] using hPosA (i.castAdd r₂)
  have hβ' (i : Fin r₂) : 0 ≤ β i := by
    let j : Fin (r₁ + r₂) := (i.castAdd r₁).cast (Nat.add_comm r₂ r₁)
    simpa [padSpectrum, j, i.isLt] using hPosB j
  have hEvt := eventually_hermitianSpectra_of_traceless_commutant hA.isHermitian hB.isHermitian
    hComm
  rw [hα, hβ] at hEvt
  have hTraceSet : {s : Fin (r₁ + r₂) → ℝ | TraceCondition (padSpectrum α : Fin (r₁ + r₂) → ℝ)
      (padSpectrum β : Fin (r₁ + r₂) → ℝ) s} = {s | TraceCondition α β s} := by
    ext s
    simp only [Set.mem_ofPred_eq, TraceCondition]
    rw [sum_padSpectrum (Nat.le_add_right r₁ r₂), sum_padSpectrum (Nat.le_add_left r₂ r₁)]
  rw [hTraceSet] at hEvt
  filter_upwards [hEvt] with s hs hSorted
  exact (twoBlockSpectra_iff_hermitian hα' hβ').mpr (hs hSorted)

end QtSelection.LR.Horn
