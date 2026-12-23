import QtSelection.LR.Horn.Spectra.SchubertPieriWordLabels
import QtSelection.LR.Horn.Spectra.SchubertRowWidthCriterion

/-!
# Assembling the counts in the Pieri specialization

At each stage the canonical predecessor partitions the next layer.
Thus one-step count equalities preserve the sum through all layers.
The last layer is the horizontal-cover sum in row projection.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {r n l d p : ℕ}

/-- Summing the one-step equalities preserves the total count through
any consecutive range of bounded Pieri word layers. -/
theorem sum_boundedPieriWordLayer_eq (a : Fin r → ℕ)
    [∀ t : ℕ, Fintype (BoundedPieriWord a n t)]
    [∀ (t : ℕ) (b : BoundedPieriWord a n t), Fintype (BoundedPieriNextIndex a b)]
    (f : ∀ t, BoundedPieriWord a n t → ℕ) (hl : l ≤ d)
    (hStep : ∀ t, l ≤ t → t < d → ∀ b : BoundedPieriWord a n t,
      f t b = ∑ i : BoundedPieriNextIndex a b, f (t+1) (boundedPieriNextWord a b i)) :
    (∑ b : BoundedPieriWord a n l, f l b) = ∑ c : BoundedPieriWord a n d, f d c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hl
  induction m with
  | zero => simp
  | succ m ih =>
    have hPrev := ih (Nat.le_add_right _ _) (fun t ht hlt ↦ hStep t ht (hlt.trans (Nat.lt_succ_self _)))
    calc
      _ = ∑ b : BoundedPieriWord a n (l+m), f (l+m) b := hPrev
      _ = ∑ b : BoundedPieriWord a n (l+m), ∑ i : BoundedPieriNextIndex a b,
          f (l+m+1) (boundedPieriNextWord a b i) := by
        apply Finset.sum_congr rfl
        intro b _
        exact hStep (l+m) (Nat.le_add_right _ _) (Nat.lt_succ_self _) b
      _ = _ := sum_boundedPieriNextWords a _

/-- The count data needed to conclude row projection. The first-layer
identity retains the four-flag number. The terminal identity assigns
each word its actual three-flag count. -/
structure SchubertPieriLayerCounts (hp : p ≤ n) (A B R C : SchubertLabel n p) (d : ℕ)
    (hD : C.val.card = A.val.card + B.val.card + R.val.card) where
  count : ∀ t, BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t → ℕ
  initial : by
    classical
    exact headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
      (card_schubertQuadrupleHeadIndices hp A B R C) hp
      (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD) =
      ∑ b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n 1, count 1 b
  step : by
    classical
    exact ∀ (t : ℕ), 1 ≤ t → t < d →
      ∀ b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t,
        count t b = ∑ i : BoundedPieriNextIndex (Fin.val ∘ schubertPieriWord hp B) b,
          count (t+1) (boundedPieriNextWord (Fin.val ∘ schubertPieriWord hp B) b i)
  terminal : ∀ b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n d,
    count d b = schubertIntersectionNumber hp A (schubertPieriWordEquivHorizontalCover (d := d) hp B b).val C

/-- A Pieri count recursion gives the actual row projection identity. -/
theorem schubertRowProjectionAt_of_layerCounts [Fintype (SchubertLabel n p)]
    (hp₀ : 0 < p) (hq : p < n) (hd : 0 < d)
    (h : ∀ (A B R C : SchubertLabel n p), R.val = rowShape d →
      ∀ hD, Nonempty (SchubertPieriLayerCounts hq.le A B R C d hD)) :
    SchubertRowProjectionAt hq.le d := by
  classical
  intro A B R C hR hD
  obtain ⟨W⟩ := h A B R C hR hD
  let a := Fin.val ∘ schubertPieriWord hq.le B
  calc
    _ = ∑ b : BoundedPieriWord a n 1, W.count 1 b := W.initial
    _ = ∑ b : BoundedPieriWord a n d, W.count d b :=
      sum_boundedPieriWordLayer_eq a W.count hd W.step
    _ = ∑ M : SchubertHorizontalCover B d, schubertIntersectionNumber hq.le A M.val C :=
      Fintype.sum_equiv (schubertPieriWordEquivHorizontalCover hq.le B) _ _ W.terminal
    _ = _ := sum_schubertIntersectionNumber_horizontalCover hq.le hp₀ hq A B R C hR

/-- The enumerative LR comparison follows once the interior row
specializations have count data for their bounded word layers. -/
theorem topDegreeSchubertIntersectionFormula_of_pieriLayerCounts
    (h : ∀ {p d : ℕ} (_ : 0 < p) (hq : p < n), 1 < d → d < n-p →
      ∀ (A B R C : SchubertLabel n p), R.val = rowShape d →
        ∀ hD, Nonempty (SchubertPieriLayerCounts hq.le A B R C d hD)) :
    TopDegreeSchubertIntersectionFormula n := by
  apply topDegreeSchubertIntersectionFormula_of_schubertRowProjection
  intro p hp₀ hq
  let _ := schubertLabelFintype hq.le
  apply schubertRowProjection_of_interior hp₀ hq
  intro d hd hWidth
  exact schubertRowProjectionAt_of_layerCounts hp₀ hq (Nat.zero_lt_of_lt hd) (h hp₀ hq hd hWidth)

end QtSelection.LR.Horn
