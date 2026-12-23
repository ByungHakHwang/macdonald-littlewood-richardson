import QtSelection.LR.Cone
import QtSelection.LR.Hive.Bridge
import QtSelection.LR.Hive.Real
import QtSelection.LR.Horn.IntegralLists

/-!
# Zero padding of positive hive boundaries

Clamping both lattice coordinates extends a positive hive by zero
boundary rows. Conversely, if a positive boundary has zero tails, the
corresponding triangular band has constant vertical labels. Restricting
to the smaller triangle therefore recovers the unpadded boundary.
-/

namespace QtSelection.LR.Cone

open Hive Horn

variable {m n : ℕ}

/-- Extend each boundary list by zero. -/
def padBoundary (n m : ℕ) : HiveBoundary n ℝ →ₗ[ℝ] HiveBoundary m ℝ where
  toFun b := (padSpectrum b.1, padSpectrum b.2.1, padSpectrum b.2.2)
  map_add' b c := by
    ext i <;> simp [padSpectrum] <;> split_ifs <;> simp
  map_smul' a b := by
    ext i <;> simp [padSpectrum]

/-- Retain the initial rows on each of the three boundary sides. -/
def prefixBoundary (h : n ≤ m) : HiveBoundary m ℝ →ₗ[ℝ] HiveBoundary n ℝ :=
  let r := LinearMap.funLeft ℝ ℝ (Fin.castLE h)
  r.prodMap (r.prodMap r)

@[simp] theorem prefixBoundary_padBoundary (h : n ≤ m) (b : HiveBoundary n ℝ) :
    prefixBoundary h (padBoundary n m b) = b := by
  ext i <;> simp [prefixBoundary, padBoundary, padSpectrum]

theorem padBoundary_injective (h : n ≤ m) : Function.Injective (padBoundary n m) :=
  (show Function.LeftInverse (prefixBoundary h) (padBoundary n m) from prefixBoundary_padBoundary h).injective

/-- The three lists vanish at all row indices beyond their prescribed lengths. -/
def BoundaryTailZero (l r o : ℕ) (b : HiveBoundary m ℝ) : Prop :=
  (∀ i : Fin m, l ≤ (i : ℕ) → b.1 i = 0) ∧
  (∀ i : Fin m, r ≤ (i : ℕ) → b.2.1 i = 0) ∧
  (∀ i : Fin m, o ≤ (i : ℕ) → b.2.2 i = 0)

theorem padBoundary_tailZero (b : HiveBoundary n ℝ) :
    BoundaryTailZero n n n (padBoundary n m b) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;> simp [padBoundary, padSpectrum, not_lt.mpr hi]

theorem padBoundary_prefixBoundary_of_tailZero (h : n ≤ m) {b : HiveBoundary m ℝ}
    (hb : BoundaryTailZero n n n b) : padBoundary n m (prefixBoundary h b) = b := by
  ext i
  · by_cases hi : (i : ℕ) < n
    · simp [padBoundary, prefixBoundary, padSpectrum, hi]
    · simpa [padBoundary, prefixBoundary, padSpectrum, hi] using (hb.1 i (not_lt.mp hi)).symm
  · by_cases hi : (i : ℕ) < n
    · simp [padBoundary, prefixBoundary, padSpectrum, hi]
    · simpa [padBoundary, prefixBoundary, padSpectrum, hi] using (hb.2.1 i (not_lt.mp hi)).symm
  · by_cases hi : (i : ℕ) < n
    · simp [padBoundary, prefixBoundary, padSpectrum, hi]
    · simpa [padBoundary, prefixBoundary, padSpectrum, hi] using (hb.2.2 i (not_lt.mp hi)).symm

private def clampedLabels (n m : ℕ) (f : Vertex n → ℝ) (p : Vertex m) : ℝ :=
  f (Vertex.chart n (min (p.val.1 : ℕ) n) (min (p.val.2 : ℕ) n)
    (min_le_min_right _ p.property) (min_le_right _ _))

private theorem clampedLabels_chart (f : Vertex n → ℝ) {j i : ℕ} (hji : j ≤ i) (hi : i ≤ m) :
    clampedLabels n m f (Vertex.chart m j i hji hi) =
      f (Vertex.chart n (min j n) (min i n) (min_le_min_right _ hji) (min_le_right _ _)) := rfl

private theorem concave_clampedLabels (h : Hive n ℝ) (hL : ∀ i, 0 ≤ (boundary h).1 i)
    (hR : ∀ i, 0 ≤ (boundary h).2.1 i) : RhombusConcave (clampedLabels n m h.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j i hji hi
    simp only [clampedLabels_chart]
    by_cases hSmall : i < n
    · simpa only [min_eq_left (by omega : j + 1 ≤ n), min_eq_left (by omega : j ≤ n),
        min_eq_left (by omega : i + 1 ≤ n), min_eq_left hSmall.le]
        using h.rhombusConcave.1 j i hji hSmall
    · simp only [min_eq_right (by omega : n ≤ i), min_eq_right (by omega : n ≤ i + 1)]
      exact le_of_eq (add_comm _ _)
  · intro j i hji hi
    simp only [clampedLabels_chart]
    by_cases hSmall : i < n
    · simpa only [min_eq_left (by omega : j + 2 ≤ n), min_eq_left (by omega : j + 1 ≤ n),
        min_eq_left (by omega : j ≤ n), min_eq_left (by omega : i + 1 ≤ n), min_eq_left hSmall.le]
        using h.rhombusConcave.2.1 j i hji hSmall
    simp only [min_eq_right (by omega : n ≤ i), min_eq_right (by omega : n ≤ i + 1)]
    by_cases hLeft : j + 2 ≤ n
    · let u : Fin n := ⟨j, by omega⟩
      let v : Fin n := ⟨j + 1, by omega⟩
      have hD := h.boundary_right_antitone (show u ≤ v by change j ≤ j + 1; omega)
      rw [boundary_right, boundary_right] at hD
      simp only [min_eq_left hLeft, min_eq_left (by omega : j ≤ n),
        min_eq_left (by omega : j + 1 ≤ n)]
      change h.val (Vertex.chart n (j + 2) n (by omega) le_rfl) -
        h.val (Vertex.chart n (j + 1) n (by omega) le_rfl) ≤
        h.val (Vertex.chart n (j + 1) n (by omega) le_rfl) -
          h.val (Vertex.chart n j n (by omega) le_rfl) at hD
      linarith only [hD]
    · by_cases hRight : n ≤ j
      · simp only [min_eq_right hRight, min_eq_right (by omega : n ≤ j + 1),
          min_eq_right (by omega : n ≤ j + 2), le_refl]
      · have hj : j + 1 = n := by omega
        let u : Fin n := ⟨j, by omega⟩
        have hLast := hR u
        rw [boundary_right] at hLast
        simp only [min_eq_left (by omega : j ≤ n), min_eq_right (by omega : n ≤ j + 1),
          min_eq_right (by omega : n ≤ j + 2)]
        change 0 ≤ h.val (Vertex.chart n (j + 1) n (by omega) le_rfl) -
          h.val (Vertex.chart n j n (by omega) le_rfl) at hLast
        simp only [hj] at hLast
        linarith only [hLast]
  · intro j i hji hi
    simp only [clampedLabels_chart]
    by_cases hSmall : i + 2 ≤ n
    · simpa only [min_eq_left (by omega : j + 1 ≤ n), min_eq_left (by omega : j ≤ n),
        min_eq_left (by omega : i ≤ n), min_eq_left (by omega : i + 1 ≤ n), min_eq_left hSmall]
        using h.rhombusConcave.2.2 j i hji hSmall
    · by_cases hLarge : n ≤ i
      · simp only [min_eq_right hLarge, min_eq_right (by omega : n ≤ i + 1),
          min_eq_right (by omega : n ≤ i + 2), le_refl]
      · have hiN : i + 1 = n := by omega
        let u : Fin n := ⟨i, by omega⟩
        have hPos := hL u
        rw [boundary_left] at hPos
        change 0 ≤ h.val (Vertex.chart n 0 (i + 1) (by omega) (by omega)) -
          h.val (Vertex.chart n 0 i (by omega) (by omega)) at hPos
        have hDiff := h.vertical_difference_ge_left (j := j) (i := i) (k := i + 1)
          hji (by omega) (by omega)
        have hStep := hPos.trans hDiff
        simp only [hiN] at hStep
        simp only [min_eq_left (by omega : j ≤ n), min_eq_left (by omega : j + 1 ≤ n),
          min_eq_left (by omega : i ≤ n), min_eq_right (by omega : n ≤ i + 1),
          min_eq_right (by omega : n ≤ i + 2)]
        linarith only [hStep]

private theorem boundaryMap_clampedLabels (hn : n ≤ m) (f : Vertex n → ℝ) :
    boundaryMap (clampedLabels n m f) = padBoundary n m (boundaryMap f) := by
  ext i <;> simp only [boundaryMap, padBoundary, padSpectrum, clampedLabels, Vertex.chart,
    Vertex.left, Vertex.right, Vertex.diagonal, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_le,
    inf_of_le_left, Fin.zero_eta, Fin.val_succ, Fin.val_castSucc, Fin.val_last, min_eq_right hn]
  all_goals
    by_cases hi : (i : ℕ) < n
    · simp only [hi, ↓reduceDIte, min_eq_left (Nat.succ_le_of_lt hi), min_eq_left hi.le,
        Fin.succ_mk, Fin.castSucc_mk, Fin.last, Nat.succ_eq_add_one]
    · have hi' : n ≤ (i : ℕ) + 1 := by omega
      simp only [hi, ↓reduceDIte, min_eq_right hi', min_eq_right (not_lt.mp hi), sub_self]

/-- Zero padding carries the positive hive boundary cone into the larger
positive boundary cone. -/
theorem padBoundary_mem_positiveBoundary (hn : n ≤ m) {b : HiveBoundary n ℝ}
    (hb : b ∈ positiveBoundary n) : padBoundary n m b ∈ positiveBoundary m := by
  obtain ⟨f, hf, rfl⟩ := hb
  obtain ⟨h₀, hC, hL, hR⟩ := mem_positiveHiveLabels_iff.mp hf
  let h : Hive n ℝ := ⟨f, h₀, hC⟩
  let g := clampedLabels n m f
  have hBoundary : boundaryMap g = padBoundary n m (boundaryMap f) :=
    boundaryMap_clampedLabels hn f
  refine ⟨g, mem_positiveHiveLabels_iff.mpr ⟨?_, concave_clampedLabels h hL hR, ?_, ?_⟩, hBoundary⟩
  · simpa [g, clampedLabels, Vertex.chart] using h₀
  · intro i
    rw [hBoundary]
    exact padSpectrum_nonneg _ hL _
  · intro i
    rw [hBoundary]
    exact padSpectrum_nonneg _ hR _

private theorem last_eq_of_tail_steps {u : Fin (m + 1) → ℝ}
    (hSteps : ∀ i : Fin m, n ≤ (i : ℕ) → u i.succ = u i.castSucc)
    {i : ℕ} (hn : n ≤ i) (hi : i ≤ m) :
    u (Fin.last m) = u ⟨i, by omega⟩ := by
  have hEqual (k : ℕ) (hik : i ≤ k) (hkm : k ≤ m) :
      u ⟨k, by omega⟩ = u ⟨i, by omega⟩ := by
    induction k, hik using Nat.le_induction with
    | base => rfl
    | succ k hik ih =>
      have hStep := hSteps ⟨k, by omega⟩ (hn.trans hik)
      exact hStep.trans (ih (by omega))
  exact hEqual m hi le_rfl

private theorem verticalStep_eq_of_tailZero (h : Hive m ℝ)
    (hTail : BoundaryTailZero n n n (boundary h)) {j i : ℕ}
    (hji : j ≤ i) (hni : n ≤ i) (him : i < m) :
    h.val (Vertex.chart m j (i + 1) (by omega) (by omega)) =
      h.val (Vertex.chart m j i hji (by omega)) := by
  have hLeft := last_eq_of_tail_steps (u := h.val ∘ Vertex.left m)
    (n := n) (fun r hr ↦ sub_eq_zero.mp (hTail.1 r hr)) (i := i + 1) (by omega) (by omega)
  have hRight := last_eq_of_tail_steps (u := h.val ∘ Vertex.right m)
    (n := n) (fun r hr ↦ sub_eq_zero.mp (hTail.2.1 r hr)) hni him.le
  have hDiagonal := last_eq_of_tail_steps (u := h.val ∘ Vertex.diagonal m)
    (n := n) (fun r hr ↦ sub_eq_zero.mp (hTail.2.2 r hr)) hni him.le
  have hDiagRight :
      h.val (Vertex.chart m i m (by omega) le_rfl) =
        h.val (Vertex.chart m i i le_rfl (by omega)) :=
    hRight.symm.trans hDiagonal
  have hUpper := h.vertical_difference_ge_left (j := i) (i := i + 1) (k := m)
    (by omega) (by omega) le_rfl
  change h.val (Vertex.left m (Fin.last m)) - h.val (Vertex.left m ⟨i + 1, by omega⟩) ≤
    h.val (Vertex.chart m i m (by omega) le_rfl) -
      h.val (Vertex.chart m i (i + 1) (by omega) (by omega)) at hUpper
  change h.val (Vertex.left m (Fin.last m)) = h.val (Vertex.left m ⟨i + 1, by omega⟩) at hLeft
  rw [hLeft, sub_self, hDiagRight] at hUpper
  have hLower := h.vertical_difference_ge_left (j := j) (i := i) (k := i + 1)
    hji (by omega) (by omega)
  have hZero := hTail.1 ⟨i, him⟩ hni
  change h.val (Vertex.chart m 0 (i + 1) (by omega) (by omega)) -
    h.val (Vertex.chart m 0 i (by omega) (by omega)) = 0 at hZero
  rw [hZero] at hLower
  let d (p : Fin (i + 1)) :=
    h.val (Vertex.chart m (p : ℕ) (i + 1) (by omega) (by omega)) -
      h.val (Vertex.chart m (p : ℕ) i (by omega) (by omega))
  have hMono : Monotone d := Fin.monotone_iff_le_succ.mpr fun p ↦ by
    have hR := h.rhombusConcave.1 (p : ℕ) i p.isLt him
    dsimp [d]
    linarith only [hR]
  have hDiff := hMono (show (⟨j, by omega⟩ : Fin (i + 1)) ≤ Fin.last i from Fin.le_last _)
  dsimp [d] at hDiff
  linarith only [hLower, hUpper, hDiff]

private theorem rightChart_eq_of_tailZero (h : Hive m ℝ)
    (hTail : BoundaryTailZero n n n (boundary h)) {j i : ℕ}
    (hji : j ≤ i) (hni : n ≤ i) (him : i ≤ m) :
    h.val (Vertex.chart m j m (by omega) le_rfl) = h.val (Vertex.chart m j i hji him) := by
  have hRows (k : ℕ) (hik : i ≤ k) (hkm : k ≤ m) :
      h.val (Vertex.chart m j k (by omega) hkm) = h.val (Vertex.chart m j i hji him) := by
    induction k, hik using Nat.le_induction with
    | base => rfl
    | succ k hik ih =>
      have hStep := verticalStep_eq_of_tailZero h hTail (hji.trans hik) (hni.trans hik) (by omega)
      exact hStep.trans (ih (by omega))
  exact hRows m him le_rfl

private def restrictedLabels (hn : n ≤ m) (f : Vertex m → ℝ) (p : Vertex n) : ℝ :=
  f (Vertex.chart m (p.val.1 : ℕ) (p.val.2 : ℕ) p.property
    ((Nat.le_of_lt_succ p.val.2.isLt).trans hn))

private theorem concave_restrictedLabels (hn : n ≤ m) (h : Hive m ℝ) :
    RhombusConcave (restrictedLabels hn h.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j i hji hi
    exact h.rhombusConcave.1 j i hji (hi.trans_le hn)
  · intro j i hji hi
    exact h.rhombusConcave.2.1 j i hji (hi.trans_le hn)
  · intro j i hji hi
    exact h.rhombusConcave.2.2 j i hji (hi.trans hn)

private theorem boundaryMap_restrictedLabels (hn : n ≤ m) (h : Hive m ℝ)
    (hTail : BoundaryTailZero n n n (boundary h)) :
    boundaryMap (restrictedLabels hn h.val) = prefixBoundary hn (boundary h) := by
  ext i
  · rfl
  · change h.val (Vertex.chart m ((i : ℕ) + 1) n (by omega) hn) -
      h.val (Vertex.chart m (i : ℕ) n (by omega) hn) =
      h.val (Vertex.chart m ((i : ℕ) + 1) m (by omega) le_rfl) -
        h.val (Vertex.chart m (i : ℕ) m (by omega) le_rfl)
    rw [rightChart_eq_of_tailZero h hTail (j := (i : ℕ) + 1) (i := n) (by omega) le_rfl hn,
      rightChart_eq_of_tailZero h hTail (j := (i : ℕ)) (i := n) (by omega) le_rfl hn]
  · rfl

/-- A feasible padded boundary restricts to its original positive boundary. -/
theorem prefixBoundary_mem_positiveBoundary_of_tailZero (hn : n ≤ m) {b : HiveBoundary m ℝ}
    (hb : b ∈ positiveBoundary m) (hTail : BoundaryTailZero n n n b) :
    prefixBoundary hn b ∈ positiveBoundary n := by
  obtain ⟨⟨h⟩, hL, hR⟩ := mem_positiveBoundary_iff.mp hb
  let f := restrictedLabels hn h.val.val
  have hEq : boundaryMap f = prefixBoundary hn b := by
    have h' := boundaryMap_restrictedLabels hn h.val (h.property.symm ▸ hTail)
    rwa [h.property] at h'
  refine ⟨f, mem_positiveHiveLabels_iff.mpr ⟨h.val.apply_origin, concave_restrictedLabels hn h.val, ?_, ?_⟩, hEq⟩
  · intro i
    rw [hEq]
    exact hL (Fin.castLE hn i)
  · intro i
    rw [hEq]
    exact hR (Fin.castLE hn i)

/-- The positive cone at rank `n` is exactly the zero-tail slice of the
larger positive boundary cone, in padded boundary coordinates. -/
theorem padBoundary_image_positiveBoundary (hn : n ≤ m) :
    padBoundary n m '' positiveBoundary n =
      positiveBoundary m ∩ {b | BoundaryTailZero n n n b} := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨padBoundary_mem_positiveBoundary hn ha, padBoundary_tailZero a⟩
  · rintro ⟨hb, hTail⟩
    exact ⟨prefixBoundary hn b, prefixBoundary_mem_positiveBoundary_of_tailZero hn hb hTail,
      padBoundary_prefixBoundary_of_tailZero hn hTail⟩

private theorem eq_zero_of_two_nonnegative_steps {x v t : ℝ}
    (hx : x = 0) (ht : 0 < t) (hPlus : 0 ≤ x + t * v) (hMinus : 0 ≤ x - t * v) : v = 0 := by
  rw [hx, zero_add] at hPlus
  rw [hx, zero_sub, neg_nonneg] at hMinus
  exact (mul_eq_zero.mp (le_antisymm hMinus hPlus)).resolve_left ht.ne'

/-- A two-sided boundary direction vanishes in every row where the
nonnegative base boundary is zero. -/
theorem tailZero_of_twoSidedDirections_positiveBoundary {b v : HiveBoundary m ℝ} {l r o : ℕ}
    (hb : BoundaryTailZero l r o b) (hv : v ∈ twoSidedDirections (positiveBoundary m) b) :
    BoundaryTailZero l r o v := by
  obtain ⟨t, ht, hp, hm⟩ := hv
  have hpIn := (mem_positiveBoundary_iff.mp hp).2
  have hmIn := (mem_positiveBoundary_iff.mp hm).2
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · exact eq_zero_of_two_nonnegative_steps (hb.1 i hi) ht (hpIn.1 i) (hmIn.1 i)
  · exact eq_zero_of_two_nonnegative_steps (hb.2.1 i hi) ht (hpIn.2 i) (hmIn.2 i)
  · exact eq_zero_of_two_nonnegative_steps (hb.2.2 i hi) ht
      (output_nonneg_of_mem_positiveBoundary hp i) (output_nonneg_of_mem_positiveBoundary hm i)

/-- Prescribing the zero tails already present at the base point does
not change the local boundary directions. The row limits may differ. -/
theorem twoSidedDirections_inter_tailZero_eq {b : HiveBoundary m ℝ} {l r o : ℕ}
    (hb : BoundaryTailZero l r o b) :
    twoSidedDirections (positiveBoundary m ∩ {y | BoundaryTailZero l r o y}) b =
      twoSidedDirections (positiveBoundary m) b := by
  ext v
  constructor
  · rintro ⟨t, ht, hp, hm⟩
    exact ⟨t, ht, hp.1, hm.1⟩
  · intro hv
    have hTail := tailZero_of_twoSidedDirections_positiveBoundary hb hv
    obtain ⟨t, ht, hp, hm⟩ := hv
    have stepTail (s : ℝ) : BoundaryTailZero l r o (b + s • v) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        change b.1 i + s * v.1 i = 0
        rw [hb.1 i hi, hTail.1 i hi, mul_zero, add_zero]
      · intro i hi
        change b.2.1 i + s * v.2.1 i = 0
        rw [hb.2.1 i hi, hTail.2.1 i hi, mul_zero, add_zero]
      · intro i hi
        change b.2.2 i + s * v.2.2 i = 0
        rw [hb.2.2 i hi, hTail.2.2 i hi, mul_zero, add_zero]
    refine ⟨t, ht, ⟨hp, stepTail t⟩, ⟨hm, ?_⟩⟩
    change BoundaryTailZero l r o (b - t • v)
    simpa only [neg_smul, ← sub_eq_add_neg] using stepTail (-t)

/-- Padded two-sided directions are all two-sided directions of the
larger positive boundary cone at the padded point. -/
theorem padBoundary_image_twoSidedDirections (hn : n ≤ m) (b : HiveBoundary n ℝ) :
    padBoundary n m '' twoSidedDirections (positiveBoundary n) b =
      twoSidedDirections (positiveBoundary m) (padBoundary n m b) := by
  rw [image_twoSidedDirections_of_unique_fibre (convex_positiveBoundary n) (padBoundary n m)
    (fun _ _ he ↦ padBoundary_injective hn he), padBoundary_image_positiveBoundary hn,
    twoSidedDirections_inter_tailZero_eq (padBoundary_tailZero b)]

/-- Zero padding preserves the dimension of the span of local positive
boundary directions. -/
theorem finrank_span_twoSidedDirections_padBoundary (hn : n ≤ m) (b : HiveBoundary n ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections (positiveBoundary m) (padBoundary n m b))) =
      Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections (positiveBoundary n) b)) := by
  rw [← padBoundary_image_twoSidedDirections hn b, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective (padBoundary n m) (padBoundary_injective hn) _).finrank_eq.symm

/-- An actual shape boundary is padded by enlarging its ambient rank. -/
theorem padBoundary_realShapeBoundary {lam mu nu : YoungDiagram}
    (hL : lam.colLen 0 ≤ n) (hR : mu.colLen 0 ≤ n) (hO : nu.colLen 0 ≤ n) :
    padBoundary n m (realBoundary (shapeBoundary n lam mu nu)) =
      realBoundary (shapeBoundary m lam mu nu) := by
  have hShape (k : ℕ) :
      realBoundary (shapeBoundary k lam mu nu) = (diagramSpectrum lam, diagramSpectrum mu, diagramSpectrum nu) := by
    ext i <;> simp [realBoundary, shapeBoundary, diagramSpectrum]
  rw [hShape n, hShape m]
  exact Prod.ext (padSpectrum_diagramSpectrum hL)
    (Prod.ext (padSpectrum_diagramSpectrum hR) (padSpectrum_diagramSpectrum hO))

/-- In the first column of an LR tableau, the squares below the inner
diagram carry distinct letters. This bounds the rank of the output by
the sum of the two input ranks. -/
theorem output_height_le_sum_input_heights_of_coefficient_pos {lam mu nu : YoungDiagram}
    (hCoeff : 0 < coefficient lam mu nu) :
    nu.colLen 0 ≤ lam.colLen 0 + mu.colLen 0 := by
  change 0 < Nat.card (TauCeti.LRTableau lam nu mu) at hCoeff
  obtain ⟨T⟩ := (Nat.card_pos_iff.mp hCoeff).1
  let l := lam.colLen 0
  let o := nu.colLen 0
  have hInner (i : Fin (o - l)) : (l + (i : ℕ), 0) ∉ lam := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    omega
  have hOuter (i : Fin (o - l)) : (l + (i : ℕ), 0) ∈ nu := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    have hi := i.isLt
    change l + (i : ℕ) < o
    omega
  have hContent (k : ℕ) : T.val.content k ≤ mu.rowLen k := by rw [T.property.1]
  let columns : Fin (o - l) → Fin (mu.colLen 0) := fun i ↦
    ⟨T.val (l + (i : ℕ)) 0, T.val.apply_lt_colLen_zero_of_content_le hContent
      (not_lt.mp fun h ↦ hInner i (YoungDiagram.mem_iff_lt_rowLen.mpr h))
      (YoungDiagram.mem_iff_lt_rowLen.mp (hOuter i))⟩
  have hStrict : StrictMono columns := by
    intro a b hab
    change T.val (l + (a : ℕ)) 0 < T.val (l + (b : ℕ)) 0
    exact T.val.col_strict (Nat.add_lt_add_left hab _) (hInner a) (hOuter b)
  have hCard := Fintype.card_le_of_injective columns hStrict.injective
  simp only [Fintype.card_fin] at hCard
  change o ≤ l + mu.colLen 0
  omega

/-- Prescribing the actual input row lengths as tail caps in the
larger cone yields the same local face span dimension as the compatible
smaller positive boundary cone. -/
theorem finrank_span_twoSidedDirections_shapeBoundary_padding {lam mu nu : YoungDiagram}
    (hn : n ≤ m) (hL : lam.colLen 0 ≤ n) (hR : mu.colLen 0 ≤ n) (hO : nu.colLen 0 ≤ n) :
    Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections
      (positiveBoundary m ∩ {b | BoundaryTailZero (lam.colLen 0) (mu.colLen 0) m b})
      (realBoundary (shapeBoundary m lam mu nu)))) =
    Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections (positiveBoundary n)
      (realBoundary (shapeBoundary n lam mu nu)))) := by
  have hTail : BoundaryTailZero (lam.colLen 0) (mu.colLen 0) m
      (realBoundary (shapeBoundary m lam mu nu)) := by
    refine ⟨?_, ?_, fun i hi ↦ (not_lt_of_ge hi i.isLt).elim⟩
    · intro i hi
      change ((lam.rowLen (i : ℕ) : ℤ) : ℝ) = 0
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi]
      norm_num
    · intro i hi
      change ((mu.rowLen (i : ℕ) : ℤ) : ℝ) = 0
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi]
      norm_num
  rw [twoSidedDirections_inter_tailZero_eq hTail, ← padBoundary_realShapeBoundary (m := m) hL hR hO]
  exact finrank_span_twoSidedDirections_padBoundary hn _

end QtSelection.LR.Cone

namespace QtSelection.LR.Hive.Measure.Inflation

open Cone

/-- The direction space of the input-row-capped LR boundary cone. -/
def cappedBoundaryDirectionSubmodule (lam mu nu : YoungDiagram) :
    Submodule ℝ (HiveBoundary (lam.colLen 0 + mu.colLen 0) ℝ) :=
  let m := lam.colLen 0 + mu.colLen 0
  Submodule.span ℝ (twoSidedDirections
    (positiveBoundary m ∩ {b | BoundaryTailZero (lam.colLen 0) (mu.colLen 0) m b})
    (realBoundary (shapeBoundary m lam mu nu)))

end QtSelection.LR.Hive.Measure.Inflation
