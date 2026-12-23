module

public import QtSelection.LR.Hive.Finite
public import QtSelection.Upstream.TauCeti.Hive.LittlewoodRichardson
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases

/-!
# Comparing the triangular chart and cyclic-boundary hive models

The hives of `QtSelection` use the chart `(j, i)` of the barycentric vertex
`(n - i, i - j, j)`, and their output side is read from the origin to the final
corner. The cyclic-boundary convention in Tau Ceti reads that side backwards,
so its third boundary list is the negated reverse of the third list of `HiveBoundary`.
-/

@[expose] public section

namespace QtSelection.LR.Hive

/-- Identify the triangular chart with the barycentric lattice. -/
def vertexEquiv (n : ℕ) : Vertex n ≃ TauCeti.Hive.Vertex n where
  toFun p := TauCeti.Hive.Vertex.ofChart n p.val.1.val p.val.2.val
    p.property (Nat.le_of_lt_succ p.val.2.isLt)
  invFun p := Vertex.chart n p.z (n - p.x) (by have := p.sum_eq; omega) (Nat.sub_le n p.x)
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · exact TauCeti.Hive.Vertex.ofChart_z _ _ _ _ _
    · change n - (TauCeti.Hive.Vertex.ofChart n _ _ _ _).x = p.val.2.val
      rw [TauCeti.Hive.Vertex.ofChart_x]
      omega
  right_inv p := TauCeti.Hive.Vertex.ofChart_z_sub_x p

@[simp] theorem vertexEquiv_chart (n j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    vertexEquiv n (Vertex.chart n j i hji hin) = TauCeti.Hive.Vertex.ofChart n j i hji hin := rfl

@[simp] theorem vertexEquiv_origin (n : ℕ) :
    vertexEquiv n (Vertex.origin n) = TauCeti.Hive.Vertex.cornerA n := by
  rw [vertexEquiv_chart, TauCeti.Hive.Vertex.ofChart_zero_zero]

@[simp] theorem vertexEquiv_left (n : ℕ) (i : Fin (n + 1)) :
    vertexEquiv n (Vertex.left n i) = TauCeti.Hive.Vertex.edgePoint n 0 i :=
  TauCeti.Hive.Vertex.ofChart_zero_left _ _ _

@[simp] theorem vertexEquiv_right (n : ℕ) (i : Fin (n + 1)) :
    vertexEquiv n (Vertex.right n i) = TauCeti.Hive.Vertex.edgePoint n 1 i :=
  TauCeti.Hive.Vertex.ofChart_right _ _ _

@[simp] theorem vertexEquiv_diagonal (n : ℕ) (i : Fin (n + 1)) :
    vertexEquiv n (Vertex.diagonal n i) = TauCeti.Hive.Vertex.edgePoint n 2 i.rev := by
  change TauCeti.Hive.Vertex.ofChart n i.val i.val le_rfl (Nat.le_of_lt_succ i.isLt) = _
  rw [TauCeti.Hive.Vertex.ofChart_self]
  congr 1
  apply Fin.ext
  rw [Fin.val_rev]
  change n - i.val = n + 1 - (i.val + 1)
  omega

section Additive

variable {R : Type*} [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R] {n : ℕ}

omit [IsOrderedAddMonoid R] in
theorem rhombusConcave_comp_vertexEquiv_iff (f : TauCeti.Hive.Vertex n → R) :
    RhombusConcave (f ∘ vertexEquiv n) ↔ TauCeti.Hive.IsRhombusConcave f := by
  rw [TauCeti.Hive.isRhombusConcave_iff_ofChart]
  simp only [RhombusConcave, DiagonalRhombi, VerticalRhombi, HorizontalRhombi,
    Function.comp_apply, vertexEquiv_chart]

/-- The two normalized hive models agree pointwise under the change of coordinates. -/
def hiveEquiv (n : ℕ) : Hive n R ≃ TauCeti.Hive n R where
  toFun h := by
    let f := h.val ∘ (vertexEquiv n).symm
    have hcomp : f ∘ vertexEquiv n = h.val := by
      funext p
      simp [f]
    have hf : TauCeti.Hive.IsRhombusConcave f :=
      (rhombusConcave_comp_vertexEquiv_iff f).mp (hcomp.symm ▸ h.rhombusConcave)
    refine ⟨f, ?_, fun hr => (TauCeti.Hive.isRhombusConcave_def f).mp hf hr⟩
    rw [← vertexEquiv_origin n]
    exact (congrFun hcomp (Vertex.origin n)).trans h.apply_origin
  invFun h := ⟨h.value ∘ vertexEquiv n,
    by simp only [Function.comp_apply, vertexEquiv_origin, h.value_cornerA'],
    (rhombusConcave_comp_vertexEquiv_iff h.value).mpr (by
      rw [TauCeti.Hive.value_eq_coe]
      exact h.isRhombusConcave)⟩
  left_inv h := by
    apply Subtype.ext
    funext p
    change h.val ((vertexEquiv n).symm (vertexEquiv n p)) = h.val p
    simp
  right_inv h := by
    apply TauCeti.Hive.ext
    intro p
    rw [← TauCeti.Hive.value_eq_coe, ← TauCeti.Hive.value_eq_coe]
    change h.value (vertexEquiv n ((vertexEquiv n).symm p)) = h.value p
    simp

@[simp] theorem hiveEquiv_eval (h : Hive n R) (p : Vertex n) :
    hiveEquiv n h (vertexEquiv n p) = h.val p := by
  rw [← TauCeti.Hive.value_eq_coe]
  change h.val ((vertexEquiv n).symm (vertexEquiv n p)) = h.val p
  simp

end Additive

section Boundary

variable {R : Type*} [AddCommGroup R] {n : ℕ}

/-- Reexpress the three boundary lists as the clockwise cyclic boundary. -/
def clockwiseBoundaryEquiv (n : ℕ) : HiveBoundary n R ≃ (Fin 3 → Fin n → R) where
  toFun b := ![b.1, b.2.1, fun i => -b.2.2 i.rev]
  invFun b := (b 0, b 1, fun i => -b 2 i.rev)
  left_inv b := by ext i <;> simp
  right_inv b := by
    funext s i
    fin_cases s <;> simp

@[simp] theorem clockwiseBoundaryEquiv_zero (b : HiveBoundary n R) (i : Fin n) :
    clockwiseBoundaryEquiv n b 0 i = b.1 i := rfl

@[simp] theorem clockwiseBoundaryEquiv_one (b : HiveBoundary n R) (i : Fin n) :
    clockwiseBoundaryEquiv n b 1 i = b.2.1 i := rfl

@[simp] theorem clockwiseBoundaryEquiv_two (b : HiveBoundary n R) (i : Fin n) :
    clockwiseBoundaryEquiv n b 2 i = -b.2.2 i.rev := rfl

variable [Preorder R] [IsOrderedAddMonoid R]

/-- The change of coordinates sends the boundary of a hive to its clockwise convention. -/
theorem hiveEquiv_boundary (h : Hive n R) :
    (hiveEquiv n h).boundary = clockwiseBoundaryEquiv n (boundary h) := by
  funext s i
  fin_cases s
  · change (hiveEquiv n h).boundary 0 i = clockwiseBoundaryEquiv n (boundary h) 0 i
    rw [TauCeti.Hive.boundary_apply, ← vertexEquiv_left, ← vertexEquiv_left]
    simp only [hiveEquiv_eval, clockwiseBoundaryEquiv_zero, boundary_left]
  · change (hiveEquiv n h).boundary 1 i = clockwiseBoundaryEquiv n (boundary h) 1 i
    rw [TauCeti.Hive.boundary_apply, ← vertexEquiv_right, ← vertexEquiv_right]
    simp only [hiveEquiv_eval, clockwiseBoundaryEquiv_one, boundary_right]
  · change (hiveEquiv n h).boundary 2 i = clockwiseBoundaryEquiv n (boundary h) 2 i
    have hstart : vertexEquiv n (Vertex.diagonal n i.rev.succ) =
        TauCeti.Hive.Vertex.edgePoint n 2 i.castSucc := by
      rw [vertexEquiv_diagonal, Fin.rev_succ, Fin.rev_rev]
    have hend : vertexEquiv n (Vertex.diagonal n i.rev.castSucc) =
        TauCeti.Hive.Vertex.edgePoint n 2 i.succ := by
      rw [vertexEquiv_diagonal, Fin.rev_castSucc, Fin.rev_rev]
    rw [TauCeti.Hive.boundary_apply, ← hstart, ← hend]
    simp only [hiveEquiv_eval, clockwiseBoundaryEquiv_two, boundary_diagonal, neg_sub]

end Boundary

/-- The hive equivalence restricts to a bijection on fixed integer boundaries. -/
def integerFibreEquiv {n : ℕ} (b : HiveBoundary n ℤ) :
    Fibre b ≃ TauCeti.Hive.FixedIntegerHive (clockwiseBoundaryEquiv n b) where
  toFun h := ⟨hiveEquiv n h.val, by rw [hiveEquiv_boundary, h.property]⟩
  invFun h := ⟨(hiveEquiv n).symm h.val, (clockwiseBoundaryEquiv n).injective (by
    rw [← hiveEquiv_boundary, Equiv.apply_symm_apply]
    exact h.property)⟩
  left_inv h := Subtype.ext ((hiveEquiv n).symm_apply_apply h.val)
  right_inv h := Subtype.ext ((hiveEquiv n).apply_symm_apply h.val)

/-- The hive boundary given by the zero-padded row lengths of three diagrams. -/
def shapeBoundary (n : ℕ) (lam mu nu : YoungDiagram) : HiveBoundary n ℤ :=
  (fun i => lam.rowLen i, fun i => mu.rowLen i, fun i => nu.rowLen i)

theorem clockwise_shapeBoundary (n : ℕ) (lam mu nu : YoungDiagram) :
    clockwiseBoundaryEquiv n (shapeBoundary n lam mu nu) =
      TauCeti.Hive.productBoundary (TauCeti.weightOfShape n lam)
        (TauCeti.weightOfShape n mu) (TauCeti.weightOfShape n nu) := by
  funext s i
  fin_cases s <;> simp [shapeBoundary]

/-- The integer hives with the boundary of three diagrams are in bijection with the usual
Littlewood–Richardson tableaux when the rank accommodates all three diagrams. -/
def shapeFibreEquivLRTableau {n : ℕ} {lam mu nu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n) :
    Fibre (shapeBoundary n lam mu nu) ≃ TauCeti.LRTableau lam nu mu := by
  refine (integerFibreEquiv _).trans ?_
  rw [clockwise_shapeBoundary]
  exact TauCeti.Hive.fixedIntegerHiveEquivLRTableau hlam hnu hmu

/-- Hive counting in the triangular chart agrees with counting Littlewood–Richardson tableaux. -/
theorem count_shapeBoundary_eq_lrTableau {n : ℕ} {lam mu nu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n) :
    count (shapeBoundary n lam mu nu) = Nat.card (TauCeti.LRTableau lam nu mu) := by
  rw [count_eq_natCard]
  exact Nat.card_congr (shapeFibreEquivLRTableau hlam hmu hnu)

end QtSelection.LR.Hive
