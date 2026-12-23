import QtSelection.LR.Hive.Finite
import Mathlib.Analysis.Convex.Basic
import Mathlib.Basic.Real.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

/-!
# Two-sided directions of hive boundary cones

Finite linear inequalities determine the local direction space at a feasible
point through their active rows. For a convex set with a unique fibre, a linear
projection is a bijection on two-sided directions at that point. This is the
local linear-algebra step in the comparison of face dimensions.
-/

namespace QtSelection.LR.Cone

open Set

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Directions in which some simultaneous positive and negative perturbation remains feasible. -/
def twoSidedDirections (C : Set E) (x : E) : Set E :=
  {v | ∃ t : ℝ, 0 < t ∧ x + t • v ∈ C ∧ x - t • v ∈ C}

/-- A finite list of homogeneous weak linear inequalities defines a cone. -/
def halfspaceCone {ι : Type*} (A : ι → E →ₗ[ℝ] ℝ) : Set E :=
  {x | ∀ i, 0 ≤ A i x}

/-- Linear directions annihilated by every inequality tight at the base point. -/
def activeKernel {ι : Type*} (A : ι → E →ₗ[ℝ] ℝ) (x : E) : Submodule ℝ E where
  carrier := {v | ∀ i, A i x = 0 → A i v = 0}
  zero_mem' := fun i _ => map_zero (A i)
  add_mem' := by
    intro v w hv hw i hi
    rw [map_add, hv i hi, hw i hi, add_zero]
  smul_mem' := by
    intro t v hv i hi
    rw [map_smul, hv i hi, smul_zero]

private theorem exists_pos_le_all {ι : Type*} [Finite ι] (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) : ∃ t : ℝ, 0 < t ∧ ∀ i, t ≤ b i := by
  cases nonempty_fintype ι
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, isEmptyElim⟩
  · obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image b Finset.univ_nonempty
    exact ⟨b j, hb j, fun i ↦ hj i (Finset.mem_univ i)⟩

/-- At a feasible point, the two-sided directions are exactly the kernel of the active rows. -/
theorem twoSidedDirections_halfspaceCone {ι : Type*} [Finite ι]
    (A : ι → E →ₗ[ℝ] ℝ) {x : E} (hx : x ∈ halfspaceCone A) :
    twoSidedDirections (halfspaceCone A) x = (activeKernel A x : Set E) := by
  classical
  ext v
  change (∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ A i (x + t • v)) ∧
    (∀ i, 0 ≤ A i (x - t • v))) ↔ ∀ i, A i x = 0 → A i v = 0
  constructor
  · rintro ⟨t, ht, hplus, hminus⟩ i hi
    have hp := hplus i
    have hm := hminus i
    rw [map_add, map_smul, hi, zero_add, smul_eq_mul] at hp
    rw [map_sub, map_smul, hi, zero_sub, smul_eq_mul] at hm
    have ht0 : t * A i v = 0 := le_antisymm (neg_nonneg.mp hm) hp
    exact (mul_eq_zero.mp ht0).resolve_left ht.ne'
  · intro hv
    let b (i : ι) := if A i x = 0 then 1 else A i x / (|A i v| + 1)
    have hb (i : ι) : 0 < b i := by
      dsimp only [b]
      split_ifs with hi
      · exact zero_lt_one
      · exact div_pos (lt_of_le_of_ne (hx i) (Ne.symm hi))
          (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
    obtain ⟨t, ht, htle⟩ := exists_pos_le_all b hb
    have habs (i : ι) : t * |A i v| ≤ A i x := by
      by_cases hi : A i x = 0
      · rw [hi, hv i hi, abs_zero, mul_zero]
      · have hpos : 0 < |A i v| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
        have hbound := htle i
        dsimp only [b] at hbound
        rw [ite_eq_right hi] at hbound
        have h' := (le_div_iff₀ hpos).mp hbound
        linarith
    refine ⟨t, ht, ?_, ?_⟩
    · intro i
      rw [map_add, map_smul, smul_eq_mul]
      have hneg := mul_le_mul_of_nonneg_left (neg_abs_le (A i v)) ht.le
      rw [mul_neg] at hneg
      linarith [habs i]
    · intro i
      rw [map_sub, map_smul, smul_eq_mul]
      exact sub_nonneg.mpr
        ((mul_le_mul_of_nonneg_left (le_abs_self (A i v)) ht.le).trans (habs i))

/-- Projection carries the two-sided direction set onto the direction set of the image when the
fibre over the base point is a singleton. Lift the two endpoints, then their midpoint belongs
to the fibre and must be the given point. -/
theorem image_twoSidedDirections_of_unique_fibre {C : Set E} (hC : Convex ℝ C)
    (L : E →ₗ[ℝ] F) {x : E}
    (hu : ∀ y ∈ C, L y = L x → y = x) :
    L '' (twoSidedDirections C x) = twoSidedDirections (L '' C) (L x) := by
  ext w
  constructor
  · rintro ⟨v, ⟨t, ht, hp, hm⟩, rfl⟩
    refine ⟨t, ht, ⟨x + t • v, hp, ?_⟩, ⟨x - t • v, hm, ?_⟩⟩
    · rw [map_add, map_smul]
    · rw [map_sub, map_smul]
  · rintro ⟨t, ht, ⟨p, hp, hLp⟩, ⟨m, hm, hLm⟩⟩
    let q : E := (1 / 2 : ℝ) • (p + m)
    have hq : q ∈ C := by
      dsimp only [q]
      rw [smul_add]
      exact hC hp hm (by norm_num) (by norm_num) (by norm_num)
    have hLmid : L q = L x := by
      dsimp only [q]
      rw [map_smul, map_add, hLp, hLm]
      have hsum : (L x + t • w) + (L x - t • w) = (2 : ℝ) • L x := by
        rw [two_smul]
        abel
      rw [hsum, smul_smul]
      norm_num
    have hmid : q = x := hu q hq hLmid
    have hsum : p + m = x + x := by
      have htwice := congrArg (fun z : E => (2 : ℝ) • z) hmid
      dsimp only [q] at htwice
      rw [smul_smul] at htwice
      norm_num [two_smul] at htwice ⊢
      exact htwice
    let v : E := t⁻¹ • (p - x)
    have hv : t • v = p - x := by
      dsimp only [v]
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have hvplus : x + t • v = p := by
      rw [hv]
      abel
    have hvminus : x - t • v = m := by
      rw [hv]
      calc
        x - (p - x) = x + x - p := by abel
        _ = p + m - p := by rw [hsum]
        _ = m := by abel
    refine ⟨v, ⟨t, ht, by rwa [hvplus], by rwa [hvminus]⟩, ?_⟩
    dsimp only [v]
    rw [map_smul, map_sub, hLp, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]

/-- A direction in the kernel cannot be two-sided at a point with unique fibre. -/
theorem eq_zero_of_twoSidedDirections_of_unique_fibre {C : Set E}
    (L : E →ₗ[ℝ] F) {x v : E} (hv : v ∈ twoSidedDirections C x)
    (hu : ∀ y ∈ C, L y = L x → y = x) (hLv : L v = 0) : v = 0 := by
  obtain ⟨t, ht, hp, _⟩ := hv
  have hplus : x + t • v = x := hu _ hp (by rw [map_add, map_smul, hLv, smul_zero, add_zero])
  have hzero : t • v = 0 := add_left_cancel (by simpa only [add_zero] using hplus)
  exact (smul_eq_zero.mp hzero).resolve_left ht.ne'

/-- At a singleton fibre, projection induces a linear equivalence from the active kernel to
its image. -/
noncomputable def activeKernelProjectionEquiv {ι : Type*} [Finite ι]
    (A : ι → E →ₗ[ℝ] ℝ) {x : E} (hx : x ∈ halfspaceCone A)
    (L : E →ₗ[ℝ] F) (hu : ∀ y ∈ halfspaceCone A, L y = L x → y = x) :
    activeKernel A x ≃ₗ[ℝ] (activeKernel A x).map L := by
  let P := activeKernel A x
  let L' : P →ₗ[ℝ] P.map L := (L.comp P.subtype).codRestrict (P.map L)
    fun v => Submodule.mem_map_of_mem v.property
  refine LinearEquiv.ofBijective L' ⟨?_, ?_⟩
  · intro v w h
    have hL := congrArg (fun z : P.map L => z.val) h
    change L (v : E) = L (w : E) at hL
    have hsub := (v - w).property
    change (v : E) - (w : E) ∈ (activeKernel A x : Set E) at hsub
    rw [← twoSidedDirections_halfspaceCone A hx] at hsub
    have hz := eq_zero_of_twoSidedDirections_of_unique_fibre L hsub hu (by rw [map_sub, hL, sub_self])
    exact Subtype.ext (sub_eq_zero.mp hz)
  · intro w
    obtain ⟨v, hv, hLv⟩ := Submodule.mem_map.mp w.property
    exact ⟨⟨v, hv⟩, Subtype.ext hLv⟩

/-- Finite weak homogeneous linear inequalities define a convex set. -/
theorem convex_halfspaceCone {ι : Type*} (A : ι → E →ₗ[ℝ] ℝ) :
    Convex ℝ (halfspaceCone A) := by
  intro x hx y hy a b ha hb _ i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Positions of either rhombus family indexed by j < i < n. -/
abbrev UpperWindow (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Positions of horizontal rhombi indexed by j ≤ i and i + 2 ≤ n. -/
abbrev AcrossWindow (n : ℕ) := {p : Vertex n // (p.1.2 : ℕ) + 2 ≤ n}

/-- The finite index of normalization, the three rhombus families, and nonnegative input rows. -/
abbrev HiveConstraint (n : ℕ) :=
  Bool ⊕ (UpperWindow n ⊕ (UpperWindow n ⊕ (AcrossWindow n ⊕ (Bool × Fin n))))

private def atVertex {n : ℕ} (p : Vertex n) : (Vertex n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj p

private def slack {n : ℕ} (a b c d : Vertex n) : (Vertex n → ℝ) →ₗ[ℝ] ℝ :=
  atVertex a + atVertex b - (atVertex c + atVertex d)

/-- The linear inequalities cutting out the positive-input hive cone. -/
def hiveConstraint (n : ℕ) :
    HiveConstraint n → (Vertex n → ℝ) →ₗ[ℝ] ℝ
  | .inl false => atVertex (Vertex.origin n)
  | .inl true => -atVertex (Vertex.origin n)
  | .inr (.inl ⟨⟨j, i⟩, hji⟩) => by
    have hj : (j : ℕ) < (i : ℕ) := hji
    exact slack (Vertex.chart n j i (by omega) (by omega))
      (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))
      (Vertex.chart n (j + 1) i (by omega) (by omega))
      (Vertex.chart n j (i + 1) (by omega) (by omega))
  | .inr (.inr (.inl ⟨⟨j, i⟩, hji⟩)) => by
    have hj : (j : ℕ) < (i : ℕ) := hji
    exact slack (Vertex.chart n (j + 1) i (by omega) (by omega))
      (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))
      (Vertex.chart n j i (by omega) (by omega))
      (Vertex.chart n (j + 2) (i + 1) (by omega) (by omega))
  | .inr (.inr (.inr (.inl ⟨⟨⟨j, i⟩, hji⟩, hin⟩))) => by
    have hj : (j : ℕ) ≤ (i : ℕ) := hji
    have hn : (i : ℕ) + 2 ≤ n := hin
    exact slack (Vertex.chart n j (i + 1) (by omega) (by omega))
      (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))
      (Vertex.chart n j i (by omega) (by omega))
      (Vertex.chart n (j + 1) (i + 2) (by omega) hn)
  | .inr (.inr (.inr (.inr (false, i)))) =>
    atVertex (Vertex.left n i.succ) - atVertex (Vertex.left n i.castSucc)
  | .inr (.inr (.inr (.inr (true, i)))) =>
    atVertex (Vertex.right n i.succ) - atVertex (Vertex.right n i.castSucc)

/-- The labels in the normalized real hive cone with nonnegative input boundaries. -/
def positiveHiveLabels (n : ℕ) : Set (Vertex n → ℝ) :=
  halfspaceCone (hiveConstraint n)

variable {n : ℕ}

theorem mem_positiveHiveLabels_iff {f : Vertex n → ℝ} :
    f ∈ positiveHiveLabels n ↔ f (Vertex.origin n) = 0 ∧ RhombusConcave f ∧
      (∀ i, 0 ≤ (Hive.boundaryMap f).1 i) ∧ (∀ i, 0 ≤ (Hive.boundaryMap f).2.1 i) := by
  constructor
  · intro h
    have hn : 0 ≤ f (Vertex.origin n) := h (.inl false)
    have hp : 0 ≤ -f (Vertex.origin n) := h (.inl true)
    refine ⟨le_antisymm (neg_nonneg.mp hp) hn, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro j i hj hi
      exact sub_nonneg.mp (h (.inr (.inl ⟨(⟨j, by omega⟩, ⟨i, hi⟩), hj⟩)))
    · intro j i hj hi
      exact sub_nonneg.mp (h (.inr (.inr (.inl ⟨(⟨j, by omega⟩, ⟨i, hi⟩), hj⟩))))
    · intro j i hj hi
      exact sub_nonneg.mp
        (h (.inr (.inr (.inr (.inl ⟨Vertex.chart n j i hj (by omega), hi⟩)))))
    · intro i
      exact h (.inr (.inr (.inr (.inr (false, i)))))
    · intro i
      exact h (.inr (.inr (.inr (.inr (true, i)))))
  · rintro ⟨h0, ⟨hd, hv, hh⟩, hl, hr⟩ w
    rcases w with b | (⟨⟨j, i⟩, hj⟩ | (⟨⟨j, i⟩, hj⟩ | (⟨⟨⟨j, i⟩, hj⟩, hi⟩ | ⟨b, i⟩)))
    · cases b
      · change 0 ≤ f (Vertex.origin n)
        rw [h0]
      · change 0 ≤ -f (Vertex.origin n)
        rw [h0, neg_zero]
    · exact sub_nonneg.mpr (hd j i hj i.isLt)
    · exact sub_nonneg.mpr (hv j i hj i.isLt)
    · exact sub_nonneg.mpr (hh j i hj hi)
    · cases b
      · exact hl i
      · exact hr i

/-- The linear extension of the boundary map to arbitrary real labels. -/
def boundaryLinearMap (n : ℕ) : (Vertex n → ℝ) →ₗ[ℝ] HiveBoundary n ℝ where
  toFun := Hive.boundaryMap
  map_add' := map_add Hive.boundaryMap
  map_smul' c f := by
    ext i <;> exact (smul_sub c _ _).symm

/-- The boundary image of the normalized positive-input hive cone. -/
def positiveBoundary (n : ℕ) : Set (HiveBoundary n ℝ) :=
  boundaryLinearMap n '' positiveHiveLabels n

theorem convex_positiveBoundary (n : ℕ) : Convex ℝ (positiveBoundary n) :=
  (convex_halfspaceCone (hiveConstraint n)).linear_image (boundaryLinearMap n)

/-- Membership in the boundary cone is witnessed by a normalized real hive with the given
boundary and nonnegative input rows. -/
theorem mem_positiveBoundary_iff {b : HiveBoundary n ℝ} :
    b ∈ positiveBoundary n ↔
      Nonempty (Hive.Fibre b) ∧ (∀ i, 0 ≤ b.1 i) ∧ (∀ i, 0 ≤ b.2.1 i) := by
  constructor
  · rintro ⟨f, hf, hb⟩
    obtain ⟨h0, hc, hl, hr⟩ := mem_positiveHiveLabels_iff.mp hf
    refine ⟨⟨⟨⟨f, h0, hc⟩, hb⟩⟩, ?_, ?_⟩
    · change Hive.boundaryMap f = b at hb
      rw [← hb]
      exact hl
    · change Hive.boundaryMap f = b at hb
      rw [← hb]
      exact hr
  · rintro ⟨⟨h⟩, hl, hr⟩
    refine ⟨h.val.val, mem_positiveHiveLabels_iff.mpr ⟨?_, ?_, ?_, ?_⟩, h.property⟩
    · exact Hive.apply_origin h.val
    · exact h.val.rhombusConcave
    · change ∀ i, 0 ≤ (Hive.boundary h.val).1 i
      rw [h.property]
      exact hl
    · change ∀ i, 0 ≤ (Hive.boundary h.val).2.1 i
      rw [h.property]
      exact hr

/-- The trace constraint and the weak decrease of all three lists on the hive boundary cone. -/
theorem constraints_of_mem_positiveBoundary {b : HiveBoundary n ℝ}
    (hb : b ∈ positiveBoundary n) :
    (∑ i, b.1 i) + (∑ i, b.2.1 i) = ∑ i, b.2.2 i ∧
      Antitone b.1 ∧ Antitone b.2.1 ∧ Antitone b.2.2 := by
  obtain ⟨⟨h⟩, _, _⟩ := mem_positiveBoundary_iff.mp hb
  rw [← h.property]
  exact ⟨h.val.boundary_trace, h.val.boundary_left_antitone,
    h.val.boundary_right_antitone, h.val.boundary_diagonal_antitone⟩

/-- The last output row is at least the sum of the last two input rows. -/
theorem boundary_last_ge_inputs {m : ℕ} (h : Hive (m + 1) ℝ) :
    (Hive.boundary h).1 (Fin.last m) + (Hive.boundary h).2.1 (Fin.last m) ≤
      (Hive.boundary h).2.2 (Fin.last m) := by
  have hv := h.vertical_difference_ge_left (j := m) (i := m) (k := m + 1)
    le_rfl (Nat.le_succ _) le_rfl
  change h.val (Vertex.left (m + 1) (Fin.last m).succ) -
      h.val (Vertex.left (m + 1) (Fin.last m).castSucc) ≤
    h.val (Vertex.right (m + 1) (Fin.last m).castSucc) -
      h.val (Vertex.diagonal (m + 1) (Fin.last m).castSucc) at hv
  rw [Hive.boundary_left, Hive.boundary_right, Hive.boundary_diagonal]
  have hlast : Vertex.diagonal (m + 1) (Fin.last m).succ =
      Vertex.right (m + 1) (Fin.last m).succ := rfl
  rw [hlast]
  linarith

/-- All output rows of a boundary in the positive-input hive cone are nonnegative. -/
theorem output_nonneg_of_mem_positiveBoundary {b : HiveBoundary n ℝ}
    (hb : b ∈ positiveBoundary n) (i : Fin n) : 0 ≤ b.2.2 i := by
  obtain ⟨⟨h⟩, hl, hr⟩ := mem_positiveBoundary_iff.mp hb
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [← h.property]
    have half := add_nonneg (hl (Fin.last m)) (hr (Fin.last m))
    rw [← h.property] at half
    exact (half.trans (boundary_last_ge_inputs h.val)).trans
      (h.val.boundary_diagonal_antitone (Fin.le_last i))

private theorem eq_labels_of_unique_fibre {h : Hive n ℝ}
    (hu : Subsingleton (Hive.Fibre (Hive.boundary h))) (f : Vertex n → ℝ)
    (hf : f ∈ positiveHiveLabels n)
    (hb : boundaryLinearMap n f = boundaryLinearMap n h.val) : f = h.val := by
  obtain ⟨h0, hc, _, _⟩ := mem_positiveHiveLabels_iff.mp hf
  let p : Hive.Fibre (Hive.boundary h) := ⟨⟨f, h0, hc⟩, hb⟩
  let q : Hive.Fibre (Hive.boundary h) := ⟨h, rfl⟩
  exact congrArg (fun z : Hive.Fibre (Hive.boundary h) => z.val.val) (hu.elim p q)

/-- At a boundary with a unique real hive, the local directions of the boundary cone are the
image of the active-constraint subspace of that hive. -/
theorem twoSidedDirections_positiveBoundary_of_unique {h : Hive n ℝ}
    (hp : h.val ∈ positiveHiveLabels n)
    (hu : Subsingleton (Hive.Fibre (Hive.boundary h))) :
    twoSidedDirections (positiveBoundary n) (Hive.boundary h) =
      (boundaryLinearMap n) '' (activeKernel (hiveConstraint n) h.val : Set (Vertex n → ℝ)) := by
  have hmap := image_twoSidedDirections_of_unique_fibre
    (convex_halfspaceCone (hiveConstraint n)) (boundaryLinearMap n) (eq_labels_of_unique_fibre hu)
  rw [twoSidedDirections_halfspaceCone (hiveConstraint n) hp] at hmap
  exact hmap.symm

/-- A unique real hive and its projected boundary direction space have the same dimension. -/
theorem finrank_boundaryDirections_of_unique {h : Hive n ℝ}
    (hp : h.val ∈ positiveHiveLabels n)
    (hu : Subsingleton (Hive.Fibre (Hive.boundary h))) :
    Module.finrank ℝ ((activeKernel (hiveConstraint n) h.val).map (boundaryLinearMap n)) =
      Module.finrank ℝ (activeKernel (hiveConstraint n) h.val) :=
  (activeKernelProjectionEquiv (hiveConstraint n) hp
    (boundaryLinearMap n) (eq_labels_of_unique_fibre hu)).finrank_eq.symm

end QtSelection.LR.Cone
