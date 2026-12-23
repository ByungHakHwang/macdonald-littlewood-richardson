module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Abel

/-!
# Hives in a triangular chart

The vertices are the pairs `(j, i)` with `0 ≤ j ≤ i ≤ n`, with corners
`A = (0, 0)`, `B = (0, n)`, and `C = (n, n)`. In each rhombus inequality, the sum of the
labels at the two obtuse corners is at least the sum at the two acute corners.
The three boundary lists run from `A` to `B`, from `B` to `C`, and from `A` to `C`.
The last convention makes the two input boundaries sum to the output boundary in total weight.

If each of finitely many boundaries is the boundary of a hive and the fibre over their sum
has at most one element, then the fibre over each of them has at most one element.
-/

@[expose] public section

namespace QtSelection.LR

/-- A vertex `(j, i)` of the finite triangular lattice, with `j ≤ i ≤ n`. -/
abbrev Vertex (n : ℕ) := {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}

namespace Vertex

/-- The vertex with coordinates `(j, i)` in the triangular chart. -/
def chart (n j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) : Vertex n :=
  ⟨(⟨j, by omega⟩, ⟨i, by omega⟩), hji⟩

/-- The initial corner `(0, 0)`. -/
abbrev origin (n : ℕ) : Vertex n := chart n 0 0 le_rfl (Nat.zero_le _)

/-- The `i`-th vertex on the side from `A` to `B`. -/
def left (n : ℕ) (i : Fin (n + 1)) : Vertex n := ⟨(0, i), Fin.zero_le _⟩

/-- The `i`-th vertex on the side from `B` to `C`. -/
def right (n : ℕ) (i : Fin (n + 1)) : Vertex n :=
  ⟨(i, Fin.last n), Fin.le_last _⟩

/-- The `i`-th vertex on the side from `A` to `C`. -/
def diagonal (n : ℕ) (i : Fin (n + 1)) : Vertex n := ⟨(i, i), le_rfl⟩

@[simp] theorem left_zero (n : ℕ) : left n 0 = origin n := rfl

@[simp] theorem right_zero (n : ℕ) : right n 0 = left n (Fin.last n) := rfl

@[simp] theorem diagonal_zero (n : ℕ) : diagonal n 0 = origin n := rfl

@[simp] theorem diagonal_last (n : ℕ) :
    diagonal n (Fin.last n) = right n (Fin.last n) := rfl

end Vertex

section Rhombi

variable {n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]

/-- Rhombi with short diagonal parallel to `(1, 1)`. -/
def DiagonalRhombi (f : Vertex n → R) : Prop :=
  ∀ j i (hji : j < i) (hin : i < n),
    f (Vertex.chart n (j + 1) i (by omega) (by omega)) +
      f (Vertex.chart n j (i + 1) (by omega) (by omega)) ≤
    f (Vertex.chart n j i (by omega) (by omega)) +
      f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))

/-- Rhombi with short diagonal parallel to `(0, 1)`. -/
def VerticalRhombi (f : Vertex n → R) : Prop :=
  ∀ j i (hji : j < i) (hin : i < n),
    f (Vertex.chart n j i (by omega) (by omega)) +
      f (Vertex.chart n (j + 2) (i + 1) (by omega) (by omega)) ≤
    f (Vertex.chart n (j + 1) i (by omega) (by omega)) +
      f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))

/-- Rhombi with short diagonal parallel to `(1, 0)`. -/
def HorizontalRhombi (f : Vertex n → R) : Prop :=
  ∀ j i (hji : j ≤ i) (hin : i + 2 ≤ n),
    f (Vertex.chart n j i hji (by omega)) +
      f (Vertex.chart n (j + 1) (i + 2) (by omega) hin) ≤
    f (Vertex.chart n j (i + 1) (by omega) (by omega)) +
      f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))

/-- All three families of unit-rhombus inequalities. -/
def RhombusConcave (f : Vertex n → R) : Prop :=
  DiagonalRhombi f ∧ VerticalRhombi f ∧ HorizontalRhombi f

theorem rhombusConcave_zero : RhombusConcave (0 : Vertex n → R) :=
  ⟨fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩

variable [IsOrderedAddMonoid R]

theorem RhombusConcave.add {f g : Vertex n → R}
    (hf : RhombusConcave f) (hg : RhombusConcave g) : RhombusConcave (f + g) := by
  rcases hf with ⟨hfd, hfv, hfh⟩
  rcases hg with ⟨hgd, hgv, hgh⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j i hji hin
    simpa only [Pi.add_apply, add_add_add_comm] using
      add_le_add (hfd j i hji hin) (hgd j i hji hin)
  · intro j i hji hin
    simpa only [Pi.add_apply, add_add_add_comm] using
      add_le_add (hfv j i hji hin) (hgv j i hji hin)
  · intro j i hji hin
    simpa only [Pi.add_apply, add_add_add_comm] using
      add_le_add (hfh j i hji hin) (hgh j i hji hin)

/-- Rhombus-concave labellings normalized to vanish at the origin. -/
def normalizedHives (n : ℕ) (R : Type*) [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] : AddSubmonoid (Vertex n → R) where
  carrier := {f | f (Vertex.origin n) = 0 ∧ RhombusConcave f}
  zero_mem' := ⟨rfl, rhombusConcave_zero⟩
  add_mem' hf hg :=
    ⟨by simp only [Pi.add_apply, hf.1, hg.1, zero_add], hf.2.add hg.2⟩

end Rhombi

/-- A normalized hive on the finite triangle of size `n`. -/
abbrev Hive (n : ℕ) (R : Type*) [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R] :=
  ↥(normalizedHives n R)

/-- A normalized hive with integer labels. -/
abbrev IntegerHive (n : ℕ) := Hive n ℤ

/-- Three lists of `n` consecutive edge differences in input-input-output order. -/
abbrev HiveBoundary (n : ℕ) (R : Type*) := (Fin n → R) × (Fin n → R) × (Fin n → R)

namespace Hive

variable {n : ℕ} {R : Type*} [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]

@[simp] theorem apply_origin (h : Hive n R) : h.val (Vertex.origin n) = 0 := h.property.1

theorem rhombusConcave (h : Hive n R) : RhombusConcave h.val := h.property.2

/-- The boundary map on ambient labellings is additive. -/
def boundaryMap : (Vertex n → R) →+ HiveBoundary n R where
  toFun h :=
    ( fun i => h (Vertex.left n i.succ) - h (Vertex.left n i.castSucc)
    , fun i => h (Vertex.right n i.succ) - h (Vertex.right n i.castSucc)
    , fun i => h (Vertex.diagonal n i.succ) - h (Vertex.diagonal n i.castSucc) )
  map_zero' := by ext <;> exact sub_zero 0
  map_add' f g := by
    ext <;> exact add_sub_add_comm _ _ _ _

/-- The two input boundary lists and the output boundary list of a normalized hive. -/
def boundary : Hive n R →+ HiveBoundary n R :=
  boundaryMap.comp (normalizedHives n R).subtype

theorem boundary_left (h : Hive n R) (i : Fin n) :
    (boundary h).1 i =
      h.val (Vertex.left n i.succ) - h.val (Vertex.left n i.castSucc) := rfl

theorem boundary_right (h : Hive n R) (i : Fin n) :
    (boundary h).2.1 i =
      h.val (Vertex.right n i.succ) - h.val (Vertex.right n i.castSucc) := rfl

theorem boundary_diagonal (h : Hive n R) (i : Fin n) :
    (boundary h).2.2 i =
      h.val (Vertex.diagonal n i.succ) - h.val (Vertex.diagonal n i.castSucc) := rfl

omit [Preorder R] [IsOrderedAddMonoid R] in
private theorem sum_consecutive_sub (f : Fin (n + 1) → R) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  have hsum : f 0 + (∑ i : Fin n, f i.succ) =
      (∑ i : Fin n, f i.castSucc) + f (Fin.last n) :=
    (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [Finset.sum_sub_distrib]
  calc
    _ = (f 0 + ∑ i : Fin n, f i.succ) - (∑ i : Fin n, f i.castSucc) - f 0 := by abel
    _ = _ := by rw [hsum]; abel

/-- The sum of the input boundary differences equals the sum of the output differences. -/
theorem boundary_trace (h : Hive n R) :
    (∑ i, (boundary h).1 i) + (∑ i, (boundary h).2.1 i) =
      ∑ i, (boundary h).2.2 i := by
  change (∑ i : Fin n, ((h.val ∘ Vertex.left n) i.succ - (h.val ∘ Vertex.left n) i.castSucc)) +
      (∑ i : Fin n, ((h.val ∘ Vertex.right n) i.succ - (h.val ∘ Vertex.right n) i.castSucc)) =
    ∑ i : Fin n, ((h.val ∘ Vertex.diagonal n) i.succ - (h.val ∘ Vertex.diagonal n) i.castSucc)
  rw [sum_consecutive_sub, sum_consecutive_sub, sum_consecutive_sub]
  simp only [Function.comp_apply, Vertex.left_zero, Vertex.right_zero,
    Vertex.diagonal_zero, Vertex.diagonal_last]
  abel

private theorem slope_le_of_rhombi {a b c u v : R}
    (hib : a + u ≤ b + v) (hie : v + c ≤ b + u) : c - b ≤ b - a := by
  have hac : a + c ≤ b + b := le_of_add_le_add_right (a := u + v) <| by
    convert add_le_add hib hie using 1 <;> abel
  calc
    c - b = (a + c) - (a + b) := by abel
    _ ≤ (b + b) - (a + b) := sub_le_sub_right hac _
    _ = b - a := by abel

/-- Successive boundary differences weakly decrease along the left side. -/
theorem boundary_left_antitone (h : Hive n R) : Antitone (boundary h).1 := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    refine Fin.antitone_iff_succ_le.mpr fun k => ?_
    have hk : k.val + 2 ≤ n + 1 := by have := k.isLt; omega
    have h1 := h.rhombusConcave.2.2 0 k.val (Nat.zero_le _) hk
    have h2 := h.rhombusConcave.1 0 (k.val + 1) (by omega) (by omega)
    exact slope_le_of_rhombi h1 h2

/-- Successive boundary differences weakly decrease along the right side. -/
theorem boundary_right_antitone (h : Hive n R) : Antitone (boundary h).2.1 := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    refine Fin.antitone_iff_succ_le.mpr fun k => ?_
    have h1 := h.rhombusConcave.1 k.val n k.isLt (Nat.lt_succ_self _)
    have h2 := h.rhombusConcave.2.1 k.val n k.isLt (Nat.lt_succ_self _)
    have h1' : h.val (Vertex.chart (n + 1) k.val (n + 1) (by omega) le_rfl) +
        h.val (Vertex.chart (n + 1) (k.val + 1) n (by omega) (by omega)) ≤
        h.val (Vertex.chart (n + 1) (k.val + 1) (n + 1) (by omega) le_rfl) +
        h.val (Vertex.chart (n + 1) k.val n (by omega) (by omega)) := by
      rwa [add_comm, add_comm (_ : R) (h.val (Vertex.chart (n + 1) k.val n (by omega) (by omega)))]
    exact slope_le_of_rhombi h1' (h2.trans_eq (add_comm _ _))

/-- Successive boundary differences weakly decrease along the output diagonal. -/
theorem boundary_diagonal_antitone (h : Hive n R) : Antitone (boundary h).2.2 := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    refine Fin.antitone_iff_succ_le.mpr fun k => ?_
    have hk : k.val + 2 ≤ n + 1 := by have := k.isLt; omega
    have h1 := h.rhombusConcave.2.2 k.val k.val le_rfl hk
    have h2 := h.rhombusConcave.2.1 k.val (k.val + 1) (by omega) (by omega)
    exact slope_le_of_rhombi (h1.trans_eq (add_comm _ _)) h2

/-- The set of normalized hives with a specified boundary. -/
abbrev Fibre (b : HiveBoundary n R) := {h : Hive n R // boundary h = b}

/-- Adding a fixed hive adds its boundary and embeds one fibre into the sum fibre. -/
def addToFibre {b : HiveBoundary n R} (g : Hive n R) :
    Fibre b ↪ Fibre (b + boundary g) where
  toFun h := ⟨h.val + g, by rw [map_add, h.property]⟩
  inj' := by
    intro h₁ h₂ heq
    apply Subtype.ext
    apply Subtype.ext
    exact add_right_cancel (congrArg (fun h => h.val.val) heq)

/-- A finite sum of boundaries with nonempty fibres has a nonempty fibre. -/
theorem nonempty_fibre_sum {ι : Type*} [DecidableEq ι] (centres : Finset ι)
    (b : ι → HiveBoundary n R) (hex : ∀ i ∈ centres, Nonempty (Fibre (b i))) :
    Nonempty (Fibre (∑ i ∈ centres, b i)) :=
  Finset.sum_induction b (fun c ↦ Nonempty (Fibre c))
    (fun _ _ ⟨x⟩ ⟨y⟩ ↦ ⟨x.val + y.val, by rw [map_add, x.property, y.property]⟩)
    ⟨0, by simp⟩ hex

/-- Given a hive for each local boundary, global uniqueness implies uniqueness for each local
boundary. -/
theorem subsingleton_fibre_of_subsingleton_sum {ι : Type*} [DecidableEq ι]
    (centres : Finset ι) (b : ι → HiveBoundary n R)
    (existsHive : ∀ i ∈ centres, Nonempty (Fibre (b i)))
    (uniqueSum : Subsingleton (Fibre (∑ i ∈ centres, b i)))
    {i : ι} (hi : i ∈ centres) : Subsingleton (Fibre (b i)) := by
  obtain ⟨⟨g, hg⟩⟩ := nonempty_fibre_sum (centres.erase i) b
    (fun j hj ↦ existsHive j (Finset.mem_of_mem_erase hj))
  have hl : b i + boundary g = ∑ j ∈ centres, b j := by
    rw [hg, add_comm, Finset.sum_erase_add _ _ hi]
  have hu : Subsingleton (Fibre (b i + boundary g)) := hl.symm ▸ uniqueSum
  exact ⟨fun a c => (addToFibre g).injective (hu.elim _ _)⟩

end Hive

end QtSelection.LR
