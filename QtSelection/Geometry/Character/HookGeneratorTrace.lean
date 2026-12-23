import QtSelection.Geometry.Column.LengthThreeHookSpan
import Mathlib.LinearAlgebra.Trace

/-!
# Trace in the six ordered hook generators

The two pairs of coordinate vectors each carry the standard three-label
representation. The oriented determinant carries the sign representation.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.Character

open Column

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]

private theorem hook_det_eq (x y : Fin 3 → A)
    (hx : x 0 + x 1 + x 2 = 0) (hy : y 0 + y 1 + y 2 = 0) :
    (Matrix.of fun i : Fin 3 ↦ ![1, x i, y i]).det =
      3 * (x 0 * y 1 - x 1 * y 0) := by
  have hx' : x 2 = -x 0 - x 1 := by linear_combination hx
  have hy' : y 2 = -y 0 - y 1 := by linear_combination hy
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hx', hy']
  ring

private theorem hook_cross_perm (x y : Fin 3 → A)
    (hx : x 0 + x 1 + x 2 = 0) (hy : y 0 + y 1 + y 2 = 0) (π : Equiv.Perm (Fin 3)) :
    x (π 0) * y (π 1) - x (π 1) * y (π 0) =
      ((Equiv.Perm.sign π : ℤ) : K) • (x 0 * y 1 - x 1 * y 0) := by
  have hsum (a : Fin 3 → A) (h : a 0 + a 1 + a 2 = 0) :
      a (π 0) + a (π 1) + a (π 2) = 0 := by
    calc
      _ = ∑ i, (a ∘ π) i := (Fin.sum_univ_three _).symm
      _ = ∑ i, a i := Equiv.sum_comp π a
      _ = 0 := (Fin.sum_univ_three a).trans h
  let M : Matrix (Fin 3) (Fin 3) A := Matrix.of fun i ↦ ![1, x i, y i]
  have h := Matrix.det_permute π M
  change (Matrix.of fun i : Fin 3 ↦ ![1, x (π i), y (π i)]).det = (Equiv.Perm.sign π : ℤ) * M.det at h
  have hd : (Matrix.of fun i : Fin 3 ↦ ![1, x (π i), y (π i)]).det =
      3 * (x (π 0) * y (π 1) - x (π 1) * y (π 0)) :=
    hook_det_eq (x ∘ π) (y ∘ π) (hsum x hx) (hsum y hy)
  rw [hd, show M.det = _ from hook_det_eq x y hx hy] at h
  change 3 * (x (π 0) * y (π 1) - x (π 1) * y (π 0)) =
    (Equiv.Perm.sign π : ℤ) * (3 * (x 0 * y 1 - x 1 * y 0)) at h
  have hUnit : IsUnit (3 : A) := by
    have hK : IsUnit (3 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using hK.map (algebraMap K A)
  apply hUnit.mul_left_cancel
  rw [Algebra.smul_def, map_intCast]
  exact h.trans (by ring)

private def hookDelta (i j : Fin 3) : K := if i = j then 1 else 0

omit [CharZero K] in
private theorem hook_delta_trace (π : Equiv.Perm (Fin 3)) :
    (hookDelta (K := K) (π 0) 0 - hookDelta (π 0) 2) +
      (hookDelta (π 1) 1 - hookDelta (π 1) 2) =
        (Fintype.card (Function.fixedPoints π) : K) - 1 := by
  have hAtTwo : (∑ i : Fin 3, hookDelta (K := K) (π i) 2) = 1 := by
    calc
      _ = ∑ i : Fin 3, hookDelta (K := K) i 2 := Equiv.sum_comp π (fun i ↦ hookDelta i 2)
      _ = _ := by rw [Fin.sum_univ_three]; norm_num [hookDelta]
  have hCount : (∑ i : Fin 3, hookDelta (K := K) (π i) i) =
      (Fintype.card (Function.fixedPoints π) : K) := by
    classical
    have hc : Fintype.card (Function.fixedPoints π) = (Finset.univ.filter (fun i : Fin 3 ↦ π i = i)).card := by
      change Fintype.card {i : Fin 3 // π i = i} = _
      exact Fintype.card_of_subtype _ (fun i ↦ Finset.mem_filter_univ i)
    rw [hc]
    simp only [hookDelta, Finset.sum_boole]
  rw [Fin.sum_univ_three] at hAtTwo hCount
  linear_combination hCount - hAtTwo

variable (c : Fin 3 → Bool → A) (B : Module.Basis (Fin 6) K A)

local notation "g" => lengthThreeHookGenerators c

omit [CharZero K] in
private theorem repr_hook_coord (hB : ⇑B = g)
    (hSum : ∀ b, c 0 b + c 1 b + c 2 b = 0) (b : Bool) (j : Fin 3) :
    (B.repr (c j b) (if b then 2 else 1) : K) = hookDelta j 0 - hookDelta j 2 ∧
      (B.repr (c j b) (if b then 4 else 3) : K) = hookDelta j 1 - hookDelta j 2 := by
  have h0 : c 0 b = B (if b then 2 else 1) := by
    rw [hB]
    cases b <;> rfl
  have h1 : c 1 b = B (if b then 4 else 3) := by
    rw [hB]
    cases b <;> rfl
  have h2 : c 2 b = - c 0 b - c 1 b := by linear_combination hSum b
  fin_cases j
  · change B.repr (c 0 b) _ = hookDelta 0 0 - hookDelta 0 2 ∧
      B.repr (c 0 b) _ = hookDelta 0 1 - hookDelta 0 2
    rw [h0]
    cases b <;> norm_num [hookDelta, Module.Basis.repr_self, Finsupp.single_apply]
  · change B.repr (c 1 b) _ = hookDelta 1 0 - hookDelta 1 2 ∧
      B.repr (c 1 b) _ = hookDelta 1 1 - hookDelta 1 2
    rw [h1]
    cases b <;> norm_num [hookDelta, Module.Basis.repr_self, Finsupp.single_apply]
  · change B.repr (c 2 b) _ = hookDelta 2 0 - hookDelta 2 2 ∧
      B.repr (c 2 b) _ = hookDelta 2 1 - hookDelta 2 2
    rw [h2, h0, h1]
    cases b <;> norm_num [hookDelta, Module.Basis.repr_self, Finsupp.single_apply]

/-- The torus-weighted label trace of the six-generator algebra. -/
theorem lengthThreeHookGenerator_trace (hB : ⇑B = g)
    (hSum : ∀ b, c 0 b + c 1 b + c 2 b = 0) (π : Equiv.Perm (Fin 3))
    (act weights : A →ₐ[K] A) (u v : K)
    (hAct : ∀ i b, act (c i b) = c (π i) b)
    (hWeight : ∀ i b, weights (c i b) = (if b then v else u) • c i b) :
    LinearMap.trace K A (weights.toLinearMap * act.toLinearMap) =
      1 + (u + v) * ((Fintype.card (Function.fixedPoints π) : K) - 1) +
        u * v * ((Equiv.Perm.sign π : ℤ) : K) := by
  let sign : K := (Equiv.Perm.sign π : ℤ)
  let F := weights.toLinearMap * act.toLinearMap
  have h0 : B 0 = (1 : A) := congrFun hB 0
  have h1 : B 1 = c 0 false := congrFun hB 1
  have h2 : B 2 = c 0 true := congrFun hB 2
  have h3 : B 3 = c 1 false := congrFun hB 3
  have h4 : B 4 = c 1 true := congrFun hB 4
  have h5 : B 5 = c 0 false * c 1 true - c 1 false * c 0 true := congrFun hB 5
  have hScale (i : Fin 3) (b : Bool) : F (c i b) = (if b then v else u) • c (π i) b := by
    change weights (act (c i b)) = _
    rw [hAct, hWeight]
  have hOne : F (B 0) = B 0 := by
    change weights (act (B 0)) = B 0
    rw [h0, map_one, map_one]
  have hSign : act (B 5) = sign • B 5 := by
    rw [h5, map_sub, map_mul, map_mul, hAct, hAct, hAct, hAct]
    exact hook_cross_perm (K := K) (fun i ↦ c i false) (fun i ↦ c i true) (hSum false) (hSum true) π
  have hWeightsFive : weights (B 5) = (u * v) • B 5 := by
    rw [h5, map_sub, map_mul, map_mul, hWeight, hWeight, hWeight, hWeight]
    simp only [Bool.false_eq_true, ite_false, ite_true, smul_mul_smul_comm, smul_sub]
  have hFive : F (B 5) = (u * v * sign) • B 5 := by
    change weights (act (B 5)) = _
    rw [hSign, map_smul, hWeightsFive, smul_smul, mul_comm sign]
  have hRepr1 : B.repr (F (B 1)) 1 = u * (hookDelta (π 0) 0 - hookDelta (π 0) 2) := by
    rw [h1, hScale]
    simpa only [Bool.false_eq_true, ite_false, map_smul, Finsupp.smul_apply, smul_eq_mul] using
      congrArg (u * ·) (repr_hook_coord c B hB hSum false (π 0)).1
  have hRepr2 : B.repr (F (B 2)) 2 = v * (hookDelta (π 0) 0 - hookDelta (π 0) 2) := by
    rw [h2, hScale]
    simpa only [ite_true, map_smul, Finsupp.smul_apply, smul_eq_mul] using
      congrArg (v * ·) (repr_hook_coord c B hB hSum true (π 0)).1
  have hRepr3 : B.repr (F (B 3)) 3 = u * (hookDelta (π 1) 1 - hookDelta (π 1) 2) := by
    rw [h3, hScale]
    simpa only [Bool.false_eq_true, ite_false, map_smul, Finsupp.smul_apply, smul_eq_mul] using
      congrArg (u * ·) (repr_hook_coord c B hB hSum false (π 1)).2
  have hRepr4 : B.repr (F (B 4)) 4 = v * (hookDelta (π 1) 1 - hookDelta (π 1) 2) := by
    rw [h4, hScale]
    simpa only [ite_true, map_smul, Finsupp.smul_apply, smul_eq_mul] using
      congrArg (v * ·) (repr_hook_coord c B hB hSum true (π 1)).2
  have hRepr0 : B.repr (F (B 0)) 0 = 1 := by simp [hOne, Module.Basis.repr_self]
  have hRepr5 : B.repr (F (B 5)) 5 = u * v * sign := by
    simp [hFive, Module.Basis.repr_self]
  change LinearMap.trace K A F = _
  rw [LinearMap.trace_eq_matrix_trace K B, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  change B.repr (F (B 0)) 0 + (B.repr (F (B 1)) 1 + (B.repr (F (B 2)) 2 +
    (B.repr (F (B 3)) 3 + (B.repr (F (B 4)) 4 + B.repr (F (B 5)) 5)))) = _
  rw [hRepr0, hRepr1, hRepr2, hRepr3, hRepr4, hRepr5, ← hook_delta_trace π]
  dsimp only [sign]
  ring

end QtSelection.Geometry.Character
