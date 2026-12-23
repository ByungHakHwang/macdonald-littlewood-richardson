module

public import QtSelection.LR.Hive
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel

/-!
# Finiteness of fixed-boundary integer hives

A boundary determines the labels on the three sides. Along each column,
the first rhombus family bounds the vertical increments from below by the
increments on the left boundary. Summing from the diagonal and up to the
top side gives lower and upper bounds on every label.
-/

public section

namespace QtSelection.LR.Hive

variable {n : ℕ} {R : Type*} [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]

omit [Preorder R] [IsOrderedAddMonoid R] in
private theorem side_eq_of_slopes {f g : Fin (n + 1) → R} (h0 : f 0 = g 0)
    (hslopes : ∀ i : Fin n, f i.succ - f i.castSucc = g i.succ - g i.castSucc) : f = g := by
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have heq := hslopes i
    rw [ih] at heq
    exact sub_left_inj.mp heq

/-- A normalized hive's boundary determines its labels on the left side. -/
theorem left_eq_of_boundary_eq {h g : Hive n R} (hb : boundary h = boundary g) :
    h.val ∘ Vertex.left n = g.val ∘ Vertex.left n :=
  side_eq_of_slopes (by simp) (fun i => congrArg (fun b => b.1 i) hb)

/-- A normalized hive's boundary determines its labels on the top side. -/
theorem right_eq_of_boundary_eq {h g : Hive n R} (hb : boundary h = boundary g) :
    h.val ∘ Vertex.right n = g.val ∘ Vertex.right n :=
  side_eq_of_slopes
    (by simpa only [Function.comp_apply, Vertex.right_zero] using
      congrFun (left_eq_of_boundary_eq hb) (Fin.last n))
    (fun i => congrArg (fun b => b.2.1 i) hb)

/-- A normalized hive's boundary determines its labels on the output diagonal. -/
theorem diagonal_eq_of_boundary_eq {h g : Hive n R} (hb : boundary h = boundary g) :
    h.val ∘ Vertex.diagonal n = g.val ∘ Vertex.diagonal n :=
  side_eq_of_slopes (by simp) (fun i => congrArg (fun b => b.2.2 i) hb)

private theorem vertical_slope_mono (h : Hive n R) {j i : ℕ} (hji : j ≤ i) (hin : i < n) :
    h.val (Vertex.chart n 0 (i + 1) (by omega) (by omega)) -
      h.val (Vertex.chart n 0 i (by omega) (by omega)) ≤
    h.val (Vertex.chart n j (i + 1) (by omega) (by omega)) -
      h.val (Vertex.chart n j i hji (by omega)) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    refine (ih (by omega)).trans ?_
    have hr := h.rhombusConcave.1 j i (by omega) hin
    apply le_of_add_le_add_right
      (a := h.val (Vertex.chart n j i (by omega) (by omega)) +
        h.val (Vertex.chart n (j + 1) i (by omega) (by omega)))
    convert hr using 1 <;> abel

/-- A vertical increment across any interval dominates the corresponding increment on the
left boundary. -/
theorem vertical_difference_ge_left (h : Hive n R) {j i k : ℕ}
    (hji : j ≤ i) (hik : i ≤ k) (hkn : k ≤ n) :
    h.val (Vertex.chart n 0 k (by omega) hkn) -
      h.val (Vertex.chart n 0 i (by omega) (by omega)) ≤
    h.val (Vertex.chart n j k (by omega) hkn) -
      h.val (Vertex.chart n j i hji (by omega)) := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have hk : k ≤ n := by omega
    have hstep := vertical_slope_mono h (show j ≤ k by omega) (show k < n by omega)
    convert add_le_add (ih hk) hstep using 1 <;> abel

private def lower (h : Hive n R) (p : Vertex n) : R :=
  h.val (Vertex.diagonal n p.val.1) + h.val (Vertex.left n p.val.2) -
    h.val (Vertex.left n p.val.1)

private def upper (h : Hive n R) (p : Vertex n) : R :=
  h.val (Vertex.right n p.val.1) + h.val (Vertex.left n p.val.2) -
    h.val (Vertex.left n (Fin.last n))

private theorem lower_le (h : Hive n R) (p : Vertex n) : lower h p ≤ h.val p := by
  rcases p with ⟨⟨j, i⟩, hji⟩
  have hdiff := vertical_difference_ge_left h
    (j := j.val) (i := j.val) (k := i.val) le_rfl hji (by omega)
  change h.val (Vertex.left n i) - h.val (Vertex.left n j) ≤
    h.val ⟨(j, i), hji⟩ - h.val (Vertex.diagonal n j) at hdiff
  dsimp [lower]
  convert add_le_add_left hdiff (h.val (Vertex.diagonal n j)) using 1 <;> abel

private theorem le_upper (h : Hive n R) (p : Vertex n) : h.val p ≤ upper h p := by
  rcases p with ⟨⟨j, i⟩, hji⟩
  have hdiff := vertical_difference_ge_left h
    (j := j.val) (i := i.val) (k := n) hji (by omega) le_rfl
  change h.val (Vertex.left n (Fin.last n)) - h.val (Vertex.left n i) ≤
    h.val (Vertex.right n j) - h.val ⟨(j, i), hji⟩ at hdiff
  dsimp [upper]
  convert add_le_add_left hdiff
    (h.val ⟨(j, i), hji⟩ + h.val (Vertex.left n i) -
      h.val (Vertex.left n (Fin.last n))) using 1 <;> abel

private theorem lower_eq_of_boundary_eq {h g : Hive n R} (hb : boundary h = boundary g)
    (p : Vertex n) : lower h p = lower g p := by
  have hlo (i : Fin (n + 1)) : h.val (Vertex.left n i) = g.val (Vertex.left n i) :=
    congrFun (left_eq_of_boundary_eq hb) i
  have hdiag (i : Fin (n + 1)) : h.val (Vertex.diagonal n i) = g.val (Vertex.diagonal n i) :=
    congrFun (diagonal_eq_of_boundary_eq hb) i
  simp only [lower, hlo, hdiag]

private theorem upper_eq_of_boundary_eq {h g : Hive n R} (hb : boundary h = boundary g)
    (p : Vertex n) : upper h p = upper g p := by
  have hlo (i : Fin (n + 1)) : h.val (Vertex.left n i) = g.val (Vertex.left n i) :=
    congrFun (left_eq_of_boundary_eq hb) i
  have ht (i : Fin (n + 1)) : h.val (Vertex.right n i) = g.val (Vertex.right n i) :=
    congrFun (right_eq_of_boundary_eq hb) i
  simp only [upper, hlo, ht]

/-- The integer hives with a prescribed boundary form a finite type. -/
theorem finite_integerFibre (b : HiveBoundary n ℤ) : Finite (Fibre b) := by
  classical
  by_cases hex : Nonempty (Fibre b)
  · let base := Classical.choice hex
    let box (p : Vertex n) : Finset ℤ := Finset.Icc (lower base.val p) (upper base.val p)
    let label (h : Fibre b) (p : Vertex n) : ↥(box p) :=
      ⟨h.val.val p, by
        apply Finset.mem_Icc.mpr
        have heq := h.property.trans base.property.symm
        exact ⟨lower_eq_of_boundary_eq heq p ▸ lower_le h.val p,
          upper_eq_of_boundary_eq heq p ▸ le_upper h.val p⟩⟩
    apply Finite.of_injective label
    intro h g heq
    apply Subtype.ext
    apply Subtype.ext
    funext p
    exact congrArg Subtype.val (congrFun heq p)
  · let _ : IsEmpty (Fibre b) := not_nonempty_iff.mp hex
    infer_instance

/-- The number of integer hives in a fixed-boundary fibre. -/
noncomputable def count (b : HiveBoundary n ℤ) : ℕ := Nat.card (Fibre b)

theorem count_eq_natCard (b : HiveBoundary n ℤ) : count b = Nat.card (Fibre b) := by
  simp only [count]

/-- Positive local hive counts are all one if the count of their total boundary is one. -/
theorem local_count_eq_one_of_count_sum_eq_one {ι : Type*} [DecidableEq ι]
    (centres : Finset ι) (b : ι → HiveBoundary n ℤ)
    (localPositive : ∀ i ∈ centres, 0 < count (b i))
    (sumOne : count (∑ i ∈ centres, b i) = 1)
    {i : ι} (hi : i ∈ centres) : count (b i) = 1 := by
  have hex (j : ι) (hj : j ∈ centres) : Nonempty (Fibre (b j)) :=
    (Nat.card_pos_iff.mp (localPositive j hj)).1
  have hone := (Nat.card_eq_one_iff_unique.mp sumOne).1
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨subsingleton_fibre_of_subsingleton_sum centres b hex hone hi, hex i hi⟩

end QtSelection.LR.Hive
