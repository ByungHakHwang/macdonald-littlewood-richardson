import QtSelection.Geometry.Column.SplittingTower

/-!
# Root coordinates and exponents in the successive splitting tower
-/

noncomputable section

open scoped Polynomial
open Polynomial

namespace QtSelection.Geometry.Column

variable {R : Type*} [CommRing R] {n : ℕ}

@[simp]
theorem splittingAlgebraSuccEquiv_coordinate_zero (p : R[X]) :
    splittingAlgebraSuccEquiv n p (splittingCoordinate p 0) =
      algebraMap (AdjoinRoot p) (RemainingSplittingAlgebra n p) (AdjoinRoot.root p) := by
  unfold splittingAlgebraSuccEquiv
  simp only [AlgEquiv.ofAlgHom_apply, splittingLift_coordinate, Fin.cons_zero]

@[simp]
theorem splittingAlgebraSuccEquiv_coordinate_succ (p : R[X]) (i : Fin n) :
    splittingAlgebraSuccEquiv n p (splittingCoordinate p i.succ) =
      splittingCoordinate (remainingRootsPolynomial p) i := by
  unfold splittingAlgebraSuccEquiv
  simp only [AlgEquiv.ofAlgHom_apply, splittingLift_coordinate, Fin.cons_succ]

theorem remainingRootsPolynomial_natDegree_succ {p : R[X]} (hp : p.Monic)
    [Nontrivial (AdjoinRoot p)] (hd : p.natDegree = n + 1) :
    (remainingRootsPolynomial p).natDegree = n := by
  rw [remainingRootsPolynomial, natDegree_divByMonic _ (monic_X_sub_C _), hp.natDegree_map,
    natDegree_X_sub_C, hd, Nat.add_sub_cancel]

/-- The exponent bounds at successive stages of the ordered splitting tower. -/
def SplittingBasisIndex : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin (n + 1) × SplittingBasisIndex n

/-- The exponent of each ordered root in a tower basis monomial. -/
def splittingBasisExponent : ∀ {n}, SplittingBasisIndex n → Fin n → ℕ
  | 0, _ => Fin.elim0
  | _ + 1, e => Fin.cons (α := fun _ ↦ ℕ) e.1.val (splittingBasisExponent e.2)

/-- The monomial that uses the top power at every root extension. -/
def splittingBasisTopIndex : ∀ n, SplittingBasisIndex n
  | 0 => ()
  | n + 1 => (Fin.last n, splittingBasisTopIndex n)

theorem splittingBasisExponent_le_rev (e : SplittingBasisIndex n) (i : Fin n) :
    splittingBasisExponent e i ≤ i.rev.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [splittingBasisExponent, Fin.cons_zero, Fin.rev_zero, Fin.val_last] using
        Nat.le_of_lt_succ e.1.isLt
    · simpa only [splittingBasisExponent, Fin.cons_succ, Fin.rev_succ, Fin.val_castSucc] using ih e.2 j

theorem splittingBasisExponent_top (i : Fin n) :
    splittingBasisExponent (splittingBasisTopIndex n) i = i.rev.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [splittingBasisTopIndex, splittingBasisExponent, Fin.cons_zero, Fin.rev_zero]
    · simpa only [splittingBasisTopIndex, splittingBasisExponent, Fin.cons_succ, Fin.rev_succ,
        Fin.val_castSucc] using ih j

theorem splittingBasisExponent_injective (n : ℕ) :
    Function.Injective (@splittingBasisExponent n) := by
  induction n with
  | zero => exact fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    intro a b h
    apply Prod.ext
    · apply Fin.ext
      exact congrFun h 0
    · apply ih
      funext j
      exact congrFun h j.succ

theorem splittingBasisExponent_eq_rev_iff (e : SplittingBasisIndex n) :
    (∀ i : Fin n, splittingBasisExponent e i = i.rev.val) ↔ e = splittingBasisTopIndex n := by
  constructor
  · intro h
    apply splittingBasisExponent_injective n
    funext i
    exact (h i).trans (splittingBasisExponent_top i).symm
  · intro h i
    rw [h, splittingBasisExponent_top]

end QtSelection.Geometry.Column
