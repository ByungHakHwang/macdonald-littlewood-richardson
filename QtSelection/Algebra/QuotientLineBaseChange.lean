import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Prod
import QtSelection.Algebra.ExteriorPowerBaseChange
import QtSelection.Algebra.SplitComplexDeterminant

/-!
# Determinant evaluation under coefficient change
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Algebra

open LinearMap Module

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

private theorem exteriorBilinear_ext
    {M N V : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
    [Module R M] [Module R N] [Module R V] {k l : ℕ}
    {f g : (⋀[R]^k M) →ₗ[R] (⋀[R]^l N) →ₗ[R] V}
    (h : ∀ a b, f (exteriorPower.ιMulti R k a) (exteriorPower.ιMulti R l b) =
      g (exteriorPower.ιMulti R k a) (exteriorPower.ιMulti R l b)) : f = g := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro a
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro b
  exact h a b

variable (M : Type*) [AddCommGroup M] [Module R M]

private theorem tensor_isBaseChange : IsBaseChange A (TensorProduct.mk R A M 1) :=
  IsBaseChange.of_equiv (LinearEquiv.refl A (A ⊗[R] M)) (fun _ ↦ rfl)

section Dual

variable [Module.Finite R M] [Module.Free R M]

/-- The coefficient-change map of the dual of a finite free module. -/
def moduleDualBaseChange : A ⊗[R] Dual R M ≃ₗ[A] Dual A (A ⊗[R] M) :=
  (tensor_isBaseChange R A M).toDualBaseChange

@[simp] theorem moduleDualBaseChange_tmul (a : A) (f : Dual R M) (v : M) :
    moduleDualBaseChange R A M (a ⊗ₜ[R] f) ((1 : A) ⊗ₜ[R] v) =
      a * algebraMap R A (f v) :=
  (tensor_isBaseChange R A M).toDualBaseChange_tmul a f v

/-- The coefficient-change map of the exterior power of the dual. -/
def exteriorDualBaseChange (n : ℕ) :
    A ⊗[R] (⋀[R]^n (Dual R M)) ≃ₗ[A] ⋀[A]^n (Dual A (A ⊗[R] M)) :=
  (exteriorPowerBaseChange R A (Dual R M) n).trans
    (exteriorMapEquiv n (moduleDualBaseChange R A M))

@[simp] theorem exteriorDualBaseChange_tmul_ιMulti (n : ℕ) (a : A) (f : Fin n → Dual R M) :
    exteriorDualBaseChange R A M n (a ⊗ₜ[R] exteriorPower.ιMulti R n f) =
      a • exteriorPower.ιMulti A n
        (fun i ↦ moduleDualBaseChange R A M ((1 : A) ⊗ₜ[R] f i)) := by
  change exteriorPower.map n (moduleDualBaseChange R A M).toLinearMap
    (exteriorPowerBaseChange R A (Dual R M) n (a ⊗ₜ[R] exteriorPower.ιMulti R n f)) = _
  rw [exteriorPowerBaseChange_tmul_ιMulti, map_smul, exteriorPower.map_apply_ιMulti]
  rfl

end Dual

section Split

variable (K Q : Type*) [AddCommGroup K] [Module R K] [AddCommGroup Q] [Module R Q]

/-- The coefficient change of a splitting, with the tensor product
distributed over the two summands. -/
def splitLinearEquivBaseChange (e : M ≃ₗ[R] K × Q) :
    (A ⊗[R] M) ≃ₗ[A] (A ⊗[R] K) × (A ⊗[R] Q) :=
  (LinearEquiv.baseChange R A M (K × Q) e).trans (TensorProduct.prodRight R A A K Q)

@[simp] theorem splitLinearEquivBaseChange_symm_tmul (e : M ≃ₗ[R] K × Q)
    (a : A) (x : K) (y : Q) :
    (splitLinearEquivBaseChange R A M K Q e).symm (a ⊗ₜ[R] x, a ⊗ₜ[R] y) =
      a ⊗ₜ[R] e.symm (x, y) := by
  change (LinearEquiv.baseChange R A (K × Q) M e.symm)
    ((TensorProduct.prodRight R A A K Q).symm (a ⊗ₜ[R] x, a ⊗ₜ[R] y)) = _
  rw [TensorProduct.prodRight_symm_tmul, LinearEquiv.baseChange_tmul]

/-- The split exterior product map commutes with coefficient extension,
independently of freeness of the summands. -/
theorem splitDeterminantLineMap_baseChange_tmul {n m : ℕ}
    (e : M ≃ₗ[R] K × Q) (x : ⋀[R]^n K) (y : ⋀[R]^m Q) :
    exteriorPowerBaseChange R A M (n + m)
        ((1 : A) ⊗ₜ[R] splitDeterminantLineMap n m e (x ⊗ₜ[R] y)) =
      splitDeterminantLineMap n m
        (splitLinearEquivBaseChange R A M K Q e)
        (exteriorPowerBaseChange R A K n ((1 : A) ⊗ₜ[R] x) ⊗ₜ[A]
          exteriorPowerBaseChange R A Q m ((1 : A) ⊗ₜ[R] y)) := by
  let S := splitDeterminantLineMap n m e
  let e' := splitLinearEquivBaseChange R A M K Q e
  let S' := splitDeterminantLineMap n m e'
  let iK := ((exteriorPowerBaseChange R A K n).toLinearMap.restrictScalars R).comp
    (TensorProduct.mk R A (⋀[R]^n K) 1)
  let iQ := ((exteriorPowerBaseChange R A Q m).toLinearMap.restrictScalars R).comp
    (TensorProduct.mk R A (⋀[R]^m Q) 1)
  let iM := ((exteriorPowerBaseChange R A M (n + m)).toLinearMap.restrictScalars R).comp
    (TensorProduct.mk R A (⋀[R]^(n + m) M) 1)
  let L := TensorProduct.curry (iM.comp S)
  let L' := ((TensorProduct.curry S').restrictScalars₁₂ R R).compl₁₂ iK iQ
  have h : L = L' := by
    apply exteriorBilinear_ext R
    intro a b
    change exteriorPowerBaseChange R A M (n + m) ((1 : A) ⊗ₜ[R]
        S (exteriorPower.ιMulti R n a ⊗ₜ[R] exteriorPower.ιMulti R m b)) =
      S' (exteriorPowerBaseChange R A K n ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R n a) ⊗ₜ[A]
        exteriorPowerBaseChange R A Q m ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R m b))
    have hS :
        S (exteriorPower.ιMulti R n a ⊗ₜ[R] exteriorPower.ιMulti R m b) =
          exteriorPower.ιMulti R (n + m)
            (e.symm ∘ Fin.append (LinearMap.inl R K Q ∘ a) (LinearMap.inr R K Q ∘ b)) :=
      splitDeterminantLineMap_ιMulti_tmul e a b
    let a' : Fin n → A ⊗[R] K := fun i ↦ (1 : A) ⊗ₜ[R] a i
    let b' : Fin m → A ⊗[R] Q := fun i ↦ (1 : A) ⊗ₜ[R] b i
    have hS' : S' (exteriorPower.ιMulti A n a' ⊗ₜ[A] exteriorPower.ιMulti A m b') =
        exteriorPower.ιMulti A (n + m)
          (e'.symm ∘ Fin.append (LinearMap.inl A (A ⊗[R] K) (A ⊗[R] Q) ∘ a')
            (LinearMap.inr A (A ⊗[R] K) (A ⊗[R] Q) ∘ b')) :=
      splitDeterminantLineMap_ιMulti_tmul e' a' b'
    simp only [hS, exteriorPowerBaseChange_tmul_ιMulti, one_smul]
    change _ = S' (exteriorPower.ιMulti A n a' ⊗ₜ[A] exteriorPower.ιMulti A m b')
    rw [hS']
    congr 1
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [e', a'] using (splitLinearEquivBaseChange_symm_tmul R A M K Q e 1 (a j) 0).symm
    · intro j
      simpa [e', b'] using (splitLinearEquivBaseChange_symm_tmul R A M K Q e 1 0 (b j)).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

end Split

end QtSelection.Algebra
