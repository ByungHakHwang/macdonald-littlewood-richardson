import QtSelection.LR.Horn.Inequalities
import QtSelection.LR.Hive.Real

/-!
# Rational approximation for the two-block Horn inequalities

A rational-linear map preserves a finite collection of positive slacks
and preserves zero slacks by linearity. Rational bounds on the coordinates
also make its images approximate the original spectra.
-/

namespace QtSelection.LR.Horn

/-- A normalized rational-linear map can approximate a finite list of real
values and preserve strict positivity on a prescribed finite list. -/
theorem exists_rationalLinearMap_close (values slacks : Finset ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : ℝ →ₗ[ℚ] ℚ, p 1 = 1 ∧ (∀ x ∈ slacks, 0 < x → 0 < p x) ∧
      ∀ x ∈ values, |(p x : ℝ) - x| < ε := by
  classical
  choose lo hlo hlo' using fun x : ℝ => exists_rat_btwn (sub_lt_self x hε)
  choose hi hhi hhi' using fun x : ℝ => exists_rat_btwn (lt_add_of_pos_right x hε)
  let lowerTests := values.image (fun x => x - (lo x : ℝ))
  let upperTests := values.image (fun x => (hi x : ℝ) - x)
  let tests := (slacks ∪ (lowerTests ∪ upperTests)).filter (fun x => 0 < x)
  obtain ⟨p, hpOne, hp⟩ := Hive.exists_rationalLinearMap_positive_on tests
    (fun x hx => (Finset.mem_filter.mp hx).2)
  have fix (q : ℚ) : p (q : ℝ) = q := by
    simpa [Rat.smul_def, hpOne] using map_smul p q (1 : ℝ)
  refine ⟨p, hpOne, ?_, ?_⟩
  · exact fun x hx hpos ↦ hp x (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hx, hpos⟩)
  · intro x hx
    have lowerMem : x - (lo x : ℝ) ∈ lowerTests := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have upperMem : (hi x : ℝ) - x ∈ upperTests := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have lower := hp _ (Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_union_left _ lowerMem), sub_pos.mpr (hlo' x)⟩)
    have upper := hp _ (Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_union_right _ upperMem), sub_pos.mpr (hhi x)⟩)
    rw [map_sub, fix, sub_pos] at lower upper
    have lowerReal : (lo x : ℝ) < (p x : ℝ) := by exact_mod_cast lower
    have upperReal : (p x : ℝ) < (hi x : ℝ) := by exact_mod_cast upper
    exact abs_lt.mpr ⟨by linarith [hlo x], by linarith [hhi' x]⟩

/-- Real two-block Horn data admit arbitrarily close rational approximations that
preserve the trace, weak decrease, nonnegativity and all two-block inequalities. -/
theorem exists_rational_twoBlock_close {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ i, 0 ≤ β i) (hγ₀ : ∀ i, 0 ≤ γ i)
    (hTrace : TraceCondition α β γ) (hHorn : TwoBlockInequalities α β γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Fin r₁ → ℚ) (b : Fin r₂ → ℚ) (c : Fin (r₁ + r₂) → ℚ),
      (Antitone a ∧ Antitone b ∧ Antitone c) ∧
      ((∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i)) ∧
      TraceCondition (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) ∧
      TwoBlockInequalities (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) ∧
      (∀ i, |(a i : ℝ) - α i| < ε) ∧ (∀ i, |(b i : ℝ) - β i| < ε) ∧
      (∀ i, |(c i : ℝ) - γ i| < ε) := by
  classical
  let X := Fin r₁ ⊕ Fin r₂ ⊕ Fin (r₁ + r₂)
  let coordinate : X → ℝ := Sum.elim α (Sum.elim β γ)
  let values := Finset.univ.image coordinate
  let gaps := (Finset.univ : Finset (X × X)).image (fun p => coordinate p.1 - coordinate p.2)
  let hornSlack (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁ + r₂))) : ℝ :=
    (∑ k ∈ K, γ k) - ((∑ i ∈ I, α i) + (∑ j ∈ J, β j))
  let hornSlacks := Finset.univ.image
    (fun p : Finset (Fin r₁) × Finset (Fin r₂) × Finset (Fin (r₁ + r₂)) =>
      hornSlack p.1 p.2.1 p.2.2)
  obtain ⟨p, _, hpStrict, hpClose⟩ :=
    exists_rationalLinearMap_close values ((values ∪ gaps) ∪ hornSlacks) hε
  have hp (x : ℝ) (hx : x ∈ (values ∪ gaps) ∪ hornSlacks) (hnonneg : 0 ≤ x) : 0 ≤ p x := by
    rcases hnonneg.eq_or_lt with hzero | hpos
    · simp [← hzero]
    · exact (hpStrict x hx hpos).le
  have coordinate_mem (i : X) : coordinate i ∈ values :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have coordinate_nonneg (i : X) (hi : 0 ≤ coordinate i) : 0 ≤ p (coordinate i) :=
    hp _ (Finset.mem_union_left _ (Finset.mem_union_left _ (coordinate_mem i))) hi
  have coordinate_le (i j : X) (hij : coordinate i ≤ coordinate j) :
      p (coordinate i) ≤ p (coordinate j) := by
    have hgap : coordinate j - coordinate i ∈ gaps :=
      Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩
    have h := hp _ (Finset.mem_union_left _ (Finset.mem_union_right _ hgap)) (sub_nonneg.mpr hij)
    rwa [map_sub, sub_nonneg] at h
  have coordinate_close (i : X) : |(p (coordinate i) : ℝ) - coordinate i| < ε :=
    hpClose _ (coordinate_mem i)
  refine ⟨p ∘ α, p ∘ β, p ∘ γ, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact coordinate_le (.inl j) (.inl i) (hα hij)
  · intro i j hij
    exact coordinate_le (.inr (.inl j)) (.inr (.inl i)) (hβ hij)
  · intro i j hij
    exact coordinate_le (.inr (.inr j)) (.inr (.inr i)) (hγ hij)
  · intro i
    exact coordinate_nonneg (.inl i) (hα₀ i)
  · intro i
    exact coordinate_nonneg (.inr (.inl i)) (hβ₀ i)
  · intro i
    exact coordinate_nonneg (.inr (.inr i)) (hγ₀ i)
  · unfold TraceCondition at *
    simpa only [map_add, map_sum, Rat.cast_add, Rat.cast_sum, Function.comp_apply] using
      congrArg (fun x : ℝ => (p x : ℝ)) hTrace
  · intro I J K hCard hCoeff
    have hmem : hornSlack I J K ∈ hornSlacks :=
      Finset.mem_image.mpr ⟨(I, J, K), Finset.mem_univ _, rfl⟩
    have h := hp _ (Finset.mem_union_right _ hmem) (sub_nonneg.mpr (hHorn I J K hCard hCoeff))
    simp only [hornSlack, map_sub, map_add, map_sum, sub_nonneg] at h
    simp only [Function.comp_apply, ← Rat.cast_sum, ← Rat.cast_add]
    exact Rat.cast_le.mpr h
  · intro i
    exact coordinate_close (.inl i)
  · intro i
    exact coordinate_close (.inr (.inl i))
  · intro i
    exact coordinate_close (.inr (.inr i))

end QtSelection.LR.Horn
