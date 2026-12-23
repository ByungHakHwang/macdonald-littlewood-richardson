import QtSelection.LR.Horn.Spectra.HornDiagonal
import QtSelection.LR.Horn.Spectra.IrreducibleSeedCurve
import QtSelection.LR.Horn.Spectra.KyFanPrefix

/-!
# An actual strict seed of the classical Horn region
-/

noncomputable section

open scoped Topology
open Filter

namespace QtSelection.LR.Horn

/-- The strict versions of the classical Horn linear inequalities. -/
def StrictClassicalInequalities {n : ℕ} (α β γ : Fin n → ℝ) : Prop :=
  ∀ (I J K : Finset (Fin n)), I.card = K.card → J.card = K.card →
    0 < K.card → K.card < n → 0 < coefficient (pi I) (pi J) (pi K) →
    (∑ k ∈ K, γ k) < (∑ i ∈ I, α i) + ∑ j ∈ J, β j

/-- Simple inputs in any positive ambient dimension admit actual locally
open Hermitian spectra satisfying every classical Horn inequality strictly.
Only the prefix trace bound is needed at the commuting point. -/
theorem exists_hermitianSpectra_strictClassicalInequalities
    {n : ℕ} (hn : 0 < n) {α β : Fin n → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β) :
    ∃ γ, StrictAnti γ ∧ HermitianSpectra α β γ ∧ StrictClassicalInequalities α β γ ∧
      ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] γ, Antitone s → HermitianSpectra α β s := by
  classical
  obtain ⟨σ, hσ, hσ₀, hOpen⟩ := exists_locally_realized_output_curve_of_strictAnti hn hα hβ
  have hOrd : ∀ᶠ t in 𝓝 (0 : ℝ), StrictAnti (σ t) := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin n, i < j → σ t j < σ t i
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i < j
    · have h₀ : σ 0 j < σ 0 i := by
        rw [hσ₀]
        exact add_lt_add (hα hij) (hβ hij)
      have hJ := ((continuous_apply j).comp hσ).continuousAt (x := 0)
      have hI := ((continuous_apply i).comp hσ).continuousAt (x := 0)
      exact (hJ.eventually_lt hI h₀).mono fun _ ht _ ↦ ht
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  have hClassBase : ClassicalInequalities α β (α+β) :=
    classicalInequalities_pointwise_add hα.antitone hβ.antitone
  have hStrict : ∀ᶠ t in 𝓝[>] (0 : ℝ), StrictClassicalInequalities α β (σ t) := by
    unfold StrictClassicalInequalities
    rw [Filter.eventually_all]
    intro I
    rw [Filter.eventually_all]
    intro J
    rw [Filter.eventually_all]
    intro K
    by_cases hTests : I.card = K.card ∧ J.card = K.card ∧ 0 < K.card ∧
        K.card < n ∧ 0 < coefficient (pi I) (pi J) (pi K)
    · obtain ⟨hI, hJ, hK, hKn, hPos⟩ := hTests
      rcases lt_or_eq_of_le (hClassBase I J K hI hJ hK hKn hPos) with hlt | he
      · have hF : Continuous (fun t : ℝ ↦ ∑ k ∈ K, σ t k) :=
          continuous_finsetSum _ fun k _ ↦ (continuous_apply k).comp hσ
        have h₀ : (∑ k ∈ K, σ 0 k) < (∑ i ∈ I, α i) + ∑ j ∈ J, β j := by
          rwa [hσ₀]
        have hAround := hF.continuousAt.eventually_lt continuous_const.continuousAt h₀
        exact (hAround.filter_mono nhdsWithin_le_nhds).mono fun _ ht _ _ _ _ _ ↦ ht
      · obtain ⟨hIK, hJK, hZero⟩ :=
          classical_inequality_eq_pointwise_add_only_prefix hα hβ I J K hI hJ hPos he
        subst I J
        have hPrefix := eq_initial_slots_of_card_pi_zero K hZero
        filter_upwards [self_mem_nhdsWithin] with t ht _ _ _ _ _
        obtain ⟨hReal, hLocal⟩ := hOpen t (show 0 < t from ht)
        have hStrictPrefix := hReal.sum_spectralPrefix_lt_of_eventually hLocal hK hKn
        simpa only [spectralPrefix, ← hPrefix] using hStrictPrefix
    · exact Eventually.of_forall fun _ hI hJ hK hKn hPos ↦
        (hTests ⟨hI, hJ, hK, hKn, hPos⟩).elim
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht₀, htOrd, htStrict⟩ :=
    (ht.and ((hOrd.filter_mono nhdsWithin_le_nhds).and hStrict)).exists
  obtain ⟨htReal, htOpen⟩ := hOpen t ht₀
  exact ⟨σ t, htOrd, htReal, htStrict, htOpen⟩

end QtSelection.LR.Horn
