module

public import QtSelection.Geometry.Cohomology.PrincipalCechDenominators
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The augmented weighted Čech complex

In degree `p` the numerator of a cochain is indexed by tuples of length
`p`. Insertion of a fixed index contracts multiplication by its weight.
-/

@[expose] public section

namespace QtSelection.Geometry.Cohomology

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {n : ℕ} (w : Fin n → R)

/-- The weighted numerator differential, with the empty tuple in degree zero. -/
def weightedCechD (p : ℕ) (a : (Fin p → Fin n) → M) (t : Fin (p + 1) → Fin n) : M :=
  ∑ j : Fin (p + 1), ((-1 : R) ^ (j : ℕ) * w (t j)) • a (t ∘ j.succAbove)

/-- The weighted differential is linear over the original ring. -/
def weightedCechDLinear (p : ℕ) :
    ((Fin p → Fin n) → M) →ₗ[R] ((Fin (p + 1) → Fin n) → M) where
  toFun := weightedCechD w p
  map_add' f g := by
    funext t
    simp only [weightedCechD, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext t
    simp only [weightedCechD, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ r _

/-- Deleting two coordinates in either order gives cancelling terms. -/
theorem weightedCechD_squared (p : ℕ) (a : (Fin p → Fin n) → M) :
    weightedCechD w (p + 1) (weightedCechD w p a) = 0 := by
  classical
  funext t
  let P := Fin (p + 2) × Fin (p + 1)
  let S : Finset P := Finset.univ.filter fun q ↦ (q.1 : ℕ) ≤ (q.2 : ℕ)
  let b (j : Fin (p + 2)) (i : Fin (p + 1)) : M :=
    (((-1 : R) ^ (j : ℕ) * w (t j)) * ((-1 : R) ^ (i : ℕ) * w (t (j.succAbove i)))) •
      a (t ∘ j.succAbove ∘ i.succAbove)
  have hexpand : weightedCechD w (p + 1) (weightedCechD w p a) t =
      ∑ q : P, b q.1 q.2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [weightedCechD, Finset.smul_sum, smul_smul, Function.comp_apply]
    rfl
  change _ = (0 : M)
  rw [hexpand, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let swap (q : P) (hq : q ∈ S) : P :=
    (q.2.succ, Fin.castLT q.1 ((Finset.mem_filter.mp hq).2.trans_lt q.2.isLt))
  apply Finset.sum_bij swap
  · intro q hq
    simp only [S, swap, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castLT] at hq ⊢
    omega
  · intro q hq q' hq' he
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun x : P ↦ (x.2 : ℕ)) he
    · apply Fin.ext
      have h := congrArg (fun x : P ↦ (x.1 : ℕ)) he
      change (q.2 : ℕ) + 1 = (q'.2 : ℕ) + 1 at h
      omega
  · rintro ⟨j, i⟩ hi
    have h : i.val < j.val := by simpa [S] using hi
    have h0 : j ≠ 0 := by intro hj; simp [hj] at h
    refine ⟨⟨i.castSucc, j.pred h0⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_pred]
      omega
    · simp [swap]
  · rintro ⟨j, i⟩ hji
    have h : j.val ≤ i.val := (Finset.mem_filter.mp hji).2
    let j' : Fin (p + 1) := Fin.castLT j (h.trans_lt i.isLt)
    have hji' : j ≤ i.castSucc := h
    have hswap : j.succAbove i = i.succ := Fin.succAbove_of_le_castSucc _ _ hji'
    have hback : i.succ.succAbove j' = j := by
      rw [Fin.succAbove_succ_of_le _ _ (show j' ≤ i from h)]
      rfl
    have hsub : i.predAbove j = j' := by
      apply Fin.ext
      rw [Fin.predAbove, dite_eq_right (not_lt_of_ge hji')]
      rfl
    have hdelete :
        t ∘ j.succAbove ∘ i.succAbove = t ∘ i.succ.succAbove ∘ j'.succAbove := by
      funext k
      have hh := Fin.succAbove_succAbove_succAbove_predAbove j i k
      rw [hswap, hsub] at hh
      exact congrArg t hh.symm
    change b j i = -b i.succ j'
    have hval : j'.val = j.val := rfl
    simp only [b, hswap, hback, hdelete, Fin.val_succ, hval, pow_succ, ← neg_smul]
    congr 1
    ring

/-- Inserting an index contracts multiplication by its weight, on the
augmented complex including the differential out of the empty tuple. -/
theorem weightedCechD_cons (p : ℕ) (a : (Fin (p + 1) → Fin n) → M)
    (i : Fin n) (t : Fin (p + 1) → Fin n) :
    weightedCechD w (p + 1) a (Fin.cons i t) =
      w i • a t - weightedCechD w p (fun s ↦ a (Fin.cons i s)) t := by
  rw [weightedCechD, Fin.sum_univ_succ, sub_eq_add_neg, weightedCechD, ← Finset.sum_neg_distrib]
  have hfirst : Fin.cons i t ∘ (0 : Fin (p + 2)).succAbove = t := by
    funext j
    simp only [Function.comp_apply, Fin.succAbove_zero, Fin.cons_succ]
  rw [hfirst]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htail : Fin.cons i t ∘ j.succ.succAbove = Fin.cons i (t ∘ j.succAbove) := by
    funext k
    refine Fin.cases ?_ (fun l ↦ ?_) k
    · simp only [Function.comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero]
    · simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]
  rw [htail, ← neg_smul]
  simp only [Fin.cons_succ, Fin.val_succ, pow_succ]
  congr 1
  ring

/-- The weighted cochain differential commutes with coefficient maps. -/
theorem weightedCechD_map {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (p : ℕ) (a : (Fin p → Fin n) → M) (t : Fin (p + 1) → Fin n) :
    f (weightedCechD w p a t) = weightedCechD w p (f ∘ a) t := by
  simp only [weightedCechD, map_sum, map_smul, Function.comp_apply]

end QtSelection.Geometry.Cohomology
