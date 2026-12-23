import QtSelection.LR.Hive.Real
import QtSelection.LR.Hive.Semigroup

/-!
# From real hive feasibility to Littlewood–Richardson saturation

Dividing the labels of a hive over a dilated boundary by the positive
dilation factor gives a real hive over the original boundary. If real
feasibility implies integer feasibility, this proves saturation for
integer hive counts and the classical Littlewood–Richardson coefficients.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- Scaling down a stretched integer hive gives a real hive with the
original boundary. -/
noncomputable def scaledIntegerFibreToReal {b : HiveBoundary n ℤ} {d : ℕ}
    (hd : 0 < d) (h : Fibre (d • b)) : Fibre (realBoundary b) := by
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let f (p : Vertex n) : ℝ := (h.val.val p : ℝ) / d
  have hLe (a b c e : Vertex n) (hLe : h.val.val a + h.val.val b ≤ h.val.val c + h.val.val e) :
      f a + f b ≤ f c + f e := by
    simp only [f, ← add_div, div_le_div_iff_of_pos_right hdR, ← Int.cast_add, Int.cast_le]
    exact hLe
  let g : Hive n ℝ := ⟨f, by simp [f],
    ⟨fun j i hj hi ↦ hLe _ _ _ _ (h.val.rhombusConcave.1 j i hj hi),
      fun j i hj hi ↦ hLe _ _ _ _ (h.val.rhombusConcave.2.1 j i hj hi),
      fun j i hj hi ↦ hLe _ _ _ _ (h.val.rhombusConcave.2.2 j i hj hi)⟩⟩
  have hSlope (a c : Vertex n) (x : ℤ) (hx : h.val.val a - h.val.val c = d • x) :
      f a - f c = (x : ℝ) := by
    simp only [f, ← sub_div, ← Int.cast_sub, hx, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    rw [mul_comm]
    exact mul_div_cancel_right₀ _ hdR.ne'
  refine ⟨g, ?_⟩
  ext i
  · rw [boundary_left]
    exact hSlope _ _ _ ((boundary_left h.val i).symm.trans (congrArg (fun c ↦ c.1 i) h.property))
  · rw [boundary_right]
    exact hSlope _ _ _ ((boundary_right h.val i).symm.trans (congrArg (fun c ↦ c.2.1 i) h.property))
  · rw [boundary_diagonal]
    exact hSlope _ _ _ ((boundary_diagonal h.val i).symm.trans (congrArg (fun c ↦ c.2.2 i) h.property))

@[simp] theorem scaledIntegerFibreToReal_apply {b : HiveBoundary n ℤ} {d : ℕ}
    (hd : 0 < d) (h : Fibre (d • b)) (p : Vertex n) :
    (scaledIntegerFibreToReal hd h).val.val p = (h.val.val p : ℝ) / d := rfl

/-- Scaling preserves distinct labelings. -/
theorem scaledIntegerFibreToReal_injective {b : HiveBoundary n ℤ} {d : ℕ} (hd : 0 < d) :
    Function.Injective (scaledIntegerFibreToReal (b := b) hd) := by
  intro g h hEq
  apply Subtype.ext
  apply Subtype.ext
  funext p
  have hp := congrArg (fun x : Fibre (realBoundary b) ↦ x.val.val p) hEq
  rw [scaledIntegerFibreToReal_apply, scaledIntegerFibreToReal_apply] at hp
  apply Int.cast_injective (α := ℝ)
  exact (div_left_inj' (Nat.cast_ne_zero.mpr hd.ne')).mp hp

/-- Include an integer hive in the real fibre over the same boundary. -/
noncomputable def integerFibreToReal {b : HiveBoundary n ℤ} (h : Fibre b) : Fibre (realBoundary b) :=
  scaledIntegerFibreToReal Nat.one_pos ⟨h.val, by simpa only [one_nsmul] using h.property⟩

@[simp] theorem integerFibreToReal_apply {b : HiveBoundary n ℤ} (h : Fibre b) (p : Vertex n) :
    (integerFibreToReal h).val.val p = (h.val.val p : ℝ) := by
  simp [integerFibreToReal]

theorem nonempty_realFibre_of_scaled_integerFibre {b : HiveBoundary n ℤ} {d : ℕ}
    (hd : 0 < d) (h : Nonempty (Fibre (d • b))) : Nonempty (Fibre (realBoundary b)) :=
  h.map (scaledIntegerFibreToReal hd)

/-- From real-to-integer feasibility on all integral boundaries at rank
`n`, nonempty integer fibres are invariant under positive dilation. -/
theorem nonempty_integerFibre_scaled_iff_of_realization
    (hInt : ∀ b : HiveBoundary n ℤ, Nonempty (Fibre (realBoundary b)) → Nonempty (Fibre b))
    (b : HiveBoundary n ℤ) {d : ℕ} (hd : 0 < d) :
    Nonempty (Fibre (d • b)) ↔ Nonempty (Fibre b) := by
  constructor
  · exact fun h ↦ hInt b (nonempty_realFibre_of_scaled_integerFibre hd h)
  · rintro ⟨h⟩
    exact ⟨⟨d • h.val, by rw [map_nsmul, h.property]⟩⟩

/-- Positivity of the hive count is invariant under positive dilation once
real feasibility implies integer feasibility. -/
theorem count_scaled_pos_iff_of_realization
    (hInt : ∀ b : HiveBoundary n ℤ, Nonempty (Fibre (realBoundary b)) → Nonempty (Fibre b))
    (b : HiveBoundary n ℤ) {d : ℕ} (hd : 0 < d) : 0 < count (d • b) ↔ 0 < count b := by
  simp only [count_eq_natCard, Nat.card_pos_iff]
  exact ⟨fun h ↦ ⟨(nonempty_integerFibre_scaled_iff_of_realization hInt b hd).mp h.1,
    finite_integerFibre b⟩, fun h ↦ ⟨(nonempty_integerFibre_scaled_iff_of_realization hInt b hd).mpr h.1,
    finite_integerFibre (d • b)⟩⟩

end QtSelection.LR.Hive.Saturation

namespace QtSelection.LR

open Hive.Saturation

/-- The integer hive realization theorem implies saturation for classical
Littlewood–Richardson coefficients. -/
theorem coefficient_stretch_pos_iff_of_hive_realization
    (hInt : ∀ (n : ℕ) (b : HiveBoundary n ℤ),
      Nonempty (Hive.Fibre (Hive.realBoundary b)) → Nonempty (Hive.Fibre b))
    {d : ℕ} (hd : 0 < d) (lam mu nu : YoungDiagram) :
    0 < coefficient (stretch d lam) (stretch d mu) (stretch d nu) ↔ 0 < coefficient lam mu nu := by
  let n := max (lam.colLen 0) (max (mu.colLen 0) (nu.colLen 0))
  have hLam : lam.colLen 0 ≤ n := le_max_left _ _
  have hMu : mu.colLen 0 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hNu : nu.colLen 0 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hHeight (p : YoungDiagram) : (stretch d p).colLen 0 = p.colLen 0 := by
    simpa using (colLen_stretch_block (n := d) (j := 0) (e := 0) p hd)
  rw [coefficient_eq_hive_count hLam hMu hNu, coefficient_eq_hive_count (n := n)
    (by rwa [hHeight]) (by rwa [hHeight]) (by rwa [hHeight]), shapeBoundary_stretch]
  exact count_scaled_pos_iff_of_realization (hInt n) _ hd

end QtSelection.LR
