import QtSelection.LR.Hive.Measure.Correspondence

/-!
# Boundary and exit fibres

Boundary parts are suffix sums of the positive-index rays. Conversely,
consecutive boundary differences determine the rays at positive indices and
the corner formulas determine the remaining rays.
-/

namespace QtSelection.LR.Hive.Measure

variable {n : ℕ} {R : Type*} [AddCommGroup R]

namespace LatticeDensities

/-- The exit densities in the three coordinate directions. -/
def exits (d : LatticeDensities R) : (ℕ → R) × (ℕ → R) × (ℕ → R) :=
  (d.leftExit, d.rightExit, d.diagonalExit)

end LatticeDensities

private theorem parts_from_exits {p q r s : ℕ → R} (h : r = s)
    (hpn : p (n + 1) = 0) (hqn : q (n + 1) = 0)
    (hpout : ∀ i, ¬ (0 < i ∧ i ≤ n) → p i = 0)
    (hqout : ∀ i, ¬ (0 < i ∧ i ≤ n) → q i = 0)
    (hr : ∀ i, 0 < i → r i = p i - p (i + 1))
    (hs : ∀ i, 0 < i → s i = q i - q (i + 1)) : p = q := by
  have telescopes (b e : ℕ → R) (hb : b (n + 1) = 0)
      (he : ∀ j, 0 < j → e j = b j - b (j + 1)) {i : ℕ} (hi : i ≤ n) (hi0 : 0 < i) :
      (∑ k ∈ Finset.Ico i (n + 1), e k) = b i := by
    calc
      _ = ∑ k ∈ Finset.Ico i (n + 1), -(b (k + 1) - b k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [he k (hi0.trans_le (Finset.mem_Ico.mp hk).1), neg_sub]
      _ = b i := by
        rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub _ (by omega), hb, zero_sub, neg_neg]
  funext i
  by_cases hi : 0 < i ∧ i ≤ n
  · rw [← telescopes p r hpn hr hi.2 hi.1, ← telescopes q s hqn hs hi.2 hi.1, h]
  · rw [hpout _ hi, hqout _ hi]

private def paddedPart (p : Fin n → R) (i : ℕ) : R :=
  if h : 0 < i ∧ i ≤ n then p ⟨i - 1, by omega⟩ else 0

private theorem paddedPart_injective : Function.Injective (paddedPart (R := R) (n := n)) := by
  intro p q h
  funext i
  have hi : 0 < i.val + 1 ∧ i.val + 1 ≤ n := ⟨Nat.succ_pos _, i.isLt⟩
  have he := congrFun h (i.val + 1)
  rw [paddedPart, paddedPart, dite_eq_left hi, dite_eq_left hi] at he
  simpa only [Nat.add_sub_cancel] using he

private theorem leftPart_padded (f : Vertex n → R) :
    leftPart f = paddedPart (Hive.boundaryMap f).1 := by
  funext i
  by_cases hi : 0 < i ∧ i ≤ n
  · rw [leftPart, paddedPart, ite_eq_left hi, dite_eq_left hi]
    rw [valueAt_chart f (Nat.zero_le _) hi.2, valueAt_chart f (Nat.zero_le _) (by omega : i - 1 ≤ n)]
    have h : i - 1 + 1 = i := by omega
    change _ = f (Vertex.chart n 0 (i - 1 + 1) (by omega) (by omega)) -
      f (Vertex.chart n 0 (i - 1) (by omega) (by omega))
    simp only [h]
  · simp [leftPart, paddedPart, hi]

private theorem rightPart_padded (f : Vertex n → R) :
    rightPart f = paddedPart (Hive.boundaryMap f).2.1 := by
  funext i
  by_cases hi : 0 < i ∧ i ≤ n
  · rw [rightPart, paddedPart, ite_eq_left hi, dite_eq_left hi]
    rw [valueAt_chart f hi.2 le_rfl, valueAt_chart f (by omega : i - 1 ≤ n) le_rfl]
    have h : i - 1 + 1 = i := by omega
    change _ = f (Vertex.chart n (i - 1 + 1) n (by omega) le_rfl) -
      f (Vertex.chart n (i - 1) n (by omega) le_rfl)
    simp only [h]
  · simp [rightPart, paddedPart, hi]

private theorem outputPart_padded (f : Vertex n → R) :
    outputPart f = paddedPart (Hive.boundaryMap f).2.2 := by
  funext i
  by_cases hi : 0 < i ∧ i ≤ n
  · rw [outputPart, paddedPart, ite_eq_left hi, dite_eq_left hi]
    rw [valueAt_chart f le_rfl hi.2, valueAt_chart f le_rfl (by omega : i - 1 ≤ n)]
    have h : i - 1 + 1 = i := by omega
    change _ = f (Vertex.chart n (i - 1 + 1) (i - 1 + 1) le_rfl (by omega)) -
      f (Vertex.chart n (i - 1) (i - 1) le_rfl (by omega))
    simp only [h]
  · simp [outputPart, paddedPart, hi]

/-- Two labellings give equal exits exactly when their hive boundaries agree. -/
theorem exits_eq_iff_boundaryMap_eq {f g : Vertex n → R} :
    (LatticeDensities.fromLabels f).exits = (LatticeDensities.fromLabels g).exits ↔
      Hive.boundaryMap f = Hive.boundaryMap g := by
  change (leftRay f, rightRay f, diagonalRay f) = (leftRay g, rightRay g, diagonalRay g) ↔ _
  constructor
  · intro h
    obtain ⟨hl, hR⟩ := Prod.mk.inj h
    obtain ⟨hr, hd⟩ := Prod.mk.inj hR
    have hp : leftPart f = leftPart g :=
      parts_from_exits (n := n) hl (by simp [leftPart]) (by simp [leftPart])
        (fun _ hi ↦ by simp [leftPart, hi]) (fun _ hi ↦ by simp [leftPart, hi])
        (fun _ hi ↦ by simp [leftRay, Nat.ne_of_gt hi])
        (fun _ hi ↦ by simp [leftRay, Nat.ne_of_gt hi])
    have hq : rightPart f = rightPart g :=
      parts_from_exits (n := n) hr (by simp [rightPart]) (by simp [rightPart])
        (fun _ hi ↦ by simp [rightPart, hi]) (fun _ hi ↦ by simp [rightPart, hi])
        (fun _ hi ↦ by simp [rightRay, Nat.ne_of_gt hi])
        (fun _ hi ↦ by simp [rightRay, Nat.ne_of_gt hi])
    have ho : outputPart f = outputPart g :=
      parts_from_exits (n := n) hd (by simp [outputPart]) (by simp [outputPart])
        (fun _ hi ↦ by simp [outputPart, hi]) (fun _ hi ↦ by simp [outputPart, hi])
        (fun _ hi ↦ by simp [diagonalRay, Nat.ne_of_gt hi])
        (fun _ hi ↦ by simp [diagonalRay, Nat.ne_of_gt hi])
    rw [leftPart_padded, leftPart_padded] at hp
    rw [rightPart_padded, rightPart_padded] at hq
    rw [outputPart_padded, outputPart_padded] at ho
    exact Prod.ext (paddedPart_injective hp) (Prod.ext (paddedPart_injective hq) (paddedPart_injective ho))
  · intro h
    have hl : leftPart f = leftPart g := by rw [leftPart_padded, leftPart_padded, h]
    have hr : rightPart f = rightPart g := by rw [rightPart_padded, rightPart_padded, h]
    have ho : outputPart f = outputPart g := by rw [outputPart_padded, outputPart_padded, h]
    exact Prod.ext (funext fun i ↦ by simp [leftRay, hl, ho])
      (Prod.ext (funext fun i ↦ by simp [rightRay, hr, ho]) (funext fun i ↦ by simp [diagonalRay, ho]))

/-- Fixing a positive hive boundary corresponds to fixing the measure exits. -/
def boundaryFibreEquivExitFibre (h : Cone.positiveHiveLabels n) :
    {f : Cone.positiveHiveLabels n // Hive.boundaryMap f.val = Hive.boundaryMap h.val} ≃
      {d : PositiveLatticeMeasure n //
        d.val.exits = ((positiveLabelsEquivLatticeMeasures n) h).val.exits} :=
  (positiveLabelsEquivLatticeMeasures n).subtypeEquiv fun _ ↦ exits_eq_iff_boundaryMap_eq.symm

/-- A positive real hive's native boundary fibre is in bijection with all
nonnegative balanced lattice measures with its prescribed exits. -/
def hiveFibreEquivExitFibre (h : Hive n ℝ) (hpos : h.val ∈ Cone.positiveHiveLabels n) :
    Hive.Fibre (Hive.boundary h) ≃ {d : PositiveLatticeMeasure n //
      d.val.exits = (LatticeDensities.fromLabels h.val).exits} := by
  let base : Cone.positiveHiveLabels n := ⟨h.val, hpos⟩
  let b := Hive.boundaryMap h.val
  have hBounds := (Cone.mem_positiveHiveLabels_iff.mp hpos).2.2
  let asPositive (k : Hive.Fibre (Hive.boundary h)) : Cone.positiveHiveLabels n := by
    have hb : Hive.boundaryMap k.val.val = b := k.property
    exact ⟨k.val.val, Cone.mem_positiveHiveLabels_iff.mpr
      ⟨k.val.property.1, k.val.rhombusConcave, by rw [hb]; exact hBounds.1,
        by rw [hb]; exact hBounds.2⟩⟩
  have e : Hive.Fibre (Hive.boundary h) ≃
      {f : Cone.positiveHiveLabels n // Hive.boundaryMap f.val = b} :=
    { toFun k := ⟨asPositive k, k.property⟩
      invFun f := by
        have hf := Cone.mem_positiveHiveLabels_iff.mp f.val.property
        exact ⟨⟨f.val.val, hf.1, hf.2.1⟩, f.property⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  exact e.trans (boundaryFibreEquivExitFibre base)

end QtSelection.LR.Hive.Measure
