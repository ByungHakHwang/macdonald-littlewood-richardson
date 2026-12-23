import QtSelection.LR.Horn.RationalDensity

/-!
# Rational approximation in spectral trace slices

A normalized rational-linear approximation preserves equalities of a
finite real spectrum and its trace against rational target values.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

/-- Rational approximations can preserve the order, strict inequalities,
nonnegative coordinates, and any rational trace of a real spectral list. -/
theorem exists_rational_spectrum_close {n : ℕ} (a : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Fin n → ℚ,
      (∀ i j, a i ≤ a j → b i ≤ b j) ∧
      (∀ i j, a i < a j → b i < b j) ∧
      (∀ i, 0 ≤ a i → 0 ≤ b i) ∧
      (∀ r : ℚ, (∑ i, a i) = (r : ℝ) → (∑ i, b i) = r) ∧
      dist (fun i ↦ (b i : ℝ)) a < ε := by
  classical
  let values := Finset.univ.image a
  let gaps := (Finset.univ : Finset (Fin n × Fin n)).image (fun p ↦ a p.2 - a p.1)
  obtain ⟨p, hpOne, hp, hpClose⟩ := exists_rationalLinearMap_close values (values ∪ gaps) hε
  have hFix (r : ℚ) : p (r : ℝ) = r := by
    simpa [Rat.smul_def, hpOne] using map_smul p r (1 : ℝ)
  have hValues (i : Fin n) : a i ∈ values := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hStrict (i j : Fin n) (hij : a i < a j) : p (a i) < p (a j) := by
    have hm : a j - a i ∈ gaps := Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
    have h := hp (a j - a i) (Finset.mem_union_right _ hm) (sub_pos.mpr hij)
    simpa only [map_sub, sub_pos] using h
  refine ⟨p ∘ a, ?_, hStrict, ?_, ?_, ?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with hij | hij
    · simp only [Function.comp_apply, hij, le_refl]
    · exact (hStrict i j hij).le
  · intro i hi
    rcases hi.eq_or_lt with he | hs
    · simp [Function.comp_apply, ← he]
    · exact (hp _ (Finset.mem_union_left _ (hValues i)) hs).le
  · intro r hr
    change (∑ i, p (a i)) = r
    rw [← map_sum, hr, hFix]
  · apply (dist_pi_lt_iff hε).mpr
    intro i
    simpa only [Real.dist_eq, Function.comp_apply] using hpClose (a i) (hValues i)

/-- A neighborhood in a trace slice over rational inputs contains a rational
list with the same weak ordering and signs as its base spectrum. -/
theorem exists_rational_spectrum_in_traceSlice_nhds {n : ℕ}
    (a b : Fin n → ℚ) {c : Fin n → ℝ}
    (hTrace : TraceCondition (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) c)
    (hc : Antitone c) (hc₀ : ∀ i, 0 ≤ c i) {U : Set (Fin n → ℝ)}
    (hU : U ∈ 𝓝[{s | TraceCondition (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) s}] c) :
    ∃ q : Fin n → ℚ, Antitone q ∧ (∀ i, 0 ≤ q i) ∧ (fun i ↦ (q i : ℝ)) ∈ U := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨q, hOrder, _, hNonneg, hSum, hDist⟩ := exists_rational_spectrum_close c hε
  have hSum' : (∑ i, q i) = (∑ i, a i) + ∑ i, b i := by
    apply hSum
    simpa only [Rat.cast_add, Rat.cast_sum] using hTrace.symm
  refine ⟨q, fun i j hij ↦ hOrder j i (hc hij), fun i ↦ hNonneg i (hc₀ i), hVU ⟨hBall hDist, ?_⟩⟩
  change TraceCondition (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) (fun i ↦ (q i : ℝ))
  unfold TraceCondition
  change (∑ i, (a i : ℝ)) + ∑ i, (b i : ℝ) = ∑ i, (q i : ℝ)
  simp only [← Rat.cast_sum, ← Rat.cast_add, hSum']

end QtSelection.LR.Horn
