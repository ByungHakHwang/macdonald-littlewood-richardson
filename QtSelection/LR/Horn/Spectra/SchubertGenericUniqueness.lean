import QtSelection.LR.Horn.Spectra.ConstructibleIncidenceDensity
import QtSelection.LR.Horn.Spectra.SchubertIncidenceDistinctEquations

/-!
# Generic uniqueness from local Schubert uniqueness

An ordinary open set on which the common incident plane is unique gives
a principal Zariski open set on which it is unique.
-/

noncomputable section

open MvPolynomial Topology
open scoped Topology

namespace QtSelection.LR.Horn

variable {ι τ : Type*} {n : ℕ}

/-- Uniqueness for a nonempty open set of matrix parameters implies
uniqueness on the nonvanishing locus of a nonzero polynomial. -/
theorem exists_principal_open_unique_matrixFlagKernel [Finite ι] [Finite τ]
    (frame : ι → τ) (S : ι → Finset (Fin n)) (r : ℕ) (k : ι → ℕ)
    {O : Set ((τ × Fin n × Fin n) → ℂ)} (hO : IsOpen O) (hne : O.Nonempty)
    (hUnique : ∀ x ∈ O, ∃! W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
      ∀ i, k i ≤ Module.finrank ℂ
        ↥(W ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b)))) :
    ∃ f : MvPolynomial (τ × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, eval x f ≠ 0 →
      ∃! W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
        ∀ i, k i ≤ Module.finrank ℂ
          ↥(W ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b))) := by
  obtain ⟨C, hC, hMem⟩ := exists_constructible_unique_matrixFlagKernel frame S r k
  obtain ⟨f, hf, hCases⟩ := exists_const_nonvanishingLocus_of_isConstructible hC
  refine ⟨f, hf, ?_⟩
  rcases hCases with hYes | hNo
  · exact fun x hx ↦ (hMem x).mp (hYes x hx)
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, hyO⟩ := (dense_eval_ne_zero hf).inter_nhds_nonempty (hO.mem_nhds hx)
    exact (hNo y hy ((hMem y).mpr (hUnique y hyO))).elim

/-- Local uniqueness at one frame tuple implies generic uniqueness. -/
theorem exists_principal_open_unique_matrixFlagKernel_of_eventually [Finite ι] [Finite τ]
    (frame : ι → τ) (S : ι → Finset (Fin n)) (r : ℕ) (k : ι → ℕ)
    (x₀ : (τ × Fin n × Fin n) → ℂ)
    (hUnique : ∀ᶠ x in 𝓝 x₀, ∃! W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
      ∀ i, k i ≤ Module.finrank ℂ
        ↥(W ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b)))) :
    ∃ f : MvPolynomial (τ × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, eval x f ≠ 0 →
      ∃! W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
        ∀ i, k i ≤ Module.finrank ℂ
          ↥(W ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b))) := by
  obtain ⟨O, hSubset, hOpen, hCenter⟩ := mem_nhds_iff.mp hUnique
  exact exists_principal_open_unique_matrixFlagKernel frame S r k hOpen ⟨x₀, hCenter⟩
    (fun _ hx ↦ hSubset hx)

end QtSelection.LR.Horn
