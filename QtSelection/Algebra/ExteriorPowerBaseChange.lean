import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# Coefficient change for exterior powers
-/

noncomputable section

open scoped TensorProduct DirectSum

namespace QtSelection.Algebra

set_option quotPrecheck false
set_option hygiene false
local notation "baseExterior" => ExteriorAlgebra.baseChangeEquiv R M A
set_option hygiene true

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

private def exteriorGradeProjection (n : ℕ) : ExteriorAlgebra R M →ₗ[R] ⋀[R]^n M :=
  (DirectSum.component R ℕ (fun i ↦ ⋀[R]^i M) n).comp
    (DirectSum.decomposeLinearEquiv (fun i ↦ ⋀[R]^i M)).toLinearMap

private theorem exteriorGradeProjection_subtype (n : ℕ) :
    (exteriorGradeProjection R M n).comp (⋀[R]^n M).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [exteriorGradeProjection, DirectSum.decomposeLinearEquiv_apply_coe]

private theorem baseExterior_ιMulti (n : ℕ) (a : Fin n → M) :
    baseExterior ((1 : A) ⊗ₜ[R] ExteriorAlgebra.ιMulti R n a) =
      ExteriorAlgebra.ιMulti A n (fun i ↦ (1 : A) ⊗ₜ[R] a i) := by
  let i : ExteriorAlgebra R M →ₐ[R] A ⊗[R] ExteriorAlgebra R M :=
    Algebra.TensorProduct.includeRight
  let f := (baseExterior).toRingHom.comp i.toRingHom
  change f (ExteriorAlgebra.ιMulti R n a) = _
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext j
  exact ExteriorAlgebra.baseChangeEquiv_apply R M A 1 (a j)

private def ambientExteriorMap (n : ℕ) :
    A ⊗[R] (⋀[R]^n M) →ₗ[A] ExteriorAlgebra A (A ⊗[R] M) :=
  (baseExterior).toLinearEquiv.toLinearMap.comp ((⋀[R]^n M).subtype.baseChange A)

private theorem ambientExteriorMap_ιMulti (n : ℕ) (v : Fin n → M) :
    ambientExteriorMap R A M n ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      (exteriorPower.ιMulti A n (fun i ↦ (1 : A) ⊗ₜ[R] v i) :
        ExteriorAlgebra A (A ⊗[R] M)) := by
  change baseExterior (((⋀[R]^n M).subtype.baseChange A)
    ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R n v)) = _
  rw [LinearMap.baseChange_tmul]
  exact baseExterior_ιMulti R A M n v

private theorem ambientExteriorMap_mem (n : ℕ) (z : A ⊗[R] (⋀[R]^n M)) :
    ambientExteriorMap R A M n z ∈ ⋀[A]^n (A ⊗[R] M) := by
  let W := ⋀[A]^n (A ⊗[R] M)
  let G := ambientExteriorMap R A M n
  let g := (G.restrictScalars R).comp (TensorProduct.mk R A (⋀[R]^n M) 1)
  have hspan : (⊤ : Submodule R (⋀[R]^n M)) ≤ (W.restrictScalars R).comap g := by
    rw [← exteriorPower.ιMulti_span R n M, Submodule.span_le]
    rintro - ⟨v, rfl⟩
    change G ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R n v) ∈ W
    rw [ambientExteriorMap_ιMulti]
    exact (exteriorPower.ιMulti A n _).prop
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    have hx : G ((1 : A) ⊗ₜ[R] x) ∈ W := hspan (Submodule.mem_top)
    simpa only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using W.smul_mem a hx
  | add t u ht hu =>
    rw [map_add]
    exact W.add_mem ht hu

private def exteriorPowerBaseChangeLinear (n : ℕ) :
    A ⊗[R] (⋀[R]^n M) →ₗ[A] ⋀[A]^n (A ⊗[R] M) :=
  (ambientExteriorMap R A M n).codRestrict _ (ambientExteriorMap_mem R A M n)

private theorem exteriorPowerBaseChangeLinear_tmul (n : ℕ) (a : A) (v : Fin n → M) :
    exteriorPowerBaseChangeLinear R A M n (a ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      a • exteriorPower.ιMulti A n (fun i ↦ (1 : A) ⊗ₜ[R] v i) := by
  have h : a ⊗ₜ[R] exteriorPower.ιMulti R n v =
      a • ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R n v) := by
    simp [TensorProduct.smul_tmul']
  rw [h, map_smul]
  congr 1
  apply Subtype.ext
  exact ambientExteriorMap_ιMulti R A M n v

private theorem span_one_tmul :
    Submodule.span A (Set.range (fun m : M ↦ (1 : A) ⊗ₜ[R] m)) = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    have hx := Submodule.subset_span (R := A) (Set.mem_range_self x :
      (1 : A) ⊗ₜ[R] x ∈ Set.range (fun m : M ↦ (1 : A) ⊗ₜ[R] m))
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      Submodule.smul_mem _ a hx
  | add x y hx hy =>
    exact Submodule.add_mem _ hx hy

private theorem exteriorGradeProjection_baseChange_leftInverse (n : ℕ) :
    Function.LeftInverse ((exteriorGradeProjection R M n).baseChange A)
      ((⋀[R]^n M).subtype.baseChange A) := by
  intro x
  have h : ((exteriorGradeProjection R M n).baseChange A).comp ((⋀[R]^n M).subtype.baseChange A) =
      LinearMap.id := by
    rw [← LinearMap.baseChange_comp, exteriorGradeProjection_subtype, LinearMap.baseChange_id]
  exact DFunLike.congr_fun h x

/-- Extension of scalars commutes with each exterior power, with no flatness
assumption on the coefficient extension. -/
def exteriorPowerBaseChange (n : ℕ) :
    A ⊗[R] (⋀[R]^n M) ≃ₗ[A] ⋀[A]^n (A ⊗[R] M) :=
  LinearEquiv.ofBijective (exteriorPowerBaseChangeLinear R A M n) (by
    constructor
    · intro x y h
      apply (exteriorGradeProjection_baseChange_leftInverse R A M n).injective
      apply (baseExterior).injective
      exact congrArg Subtype.val h
    · rw [← LinearMap.range_eq_top]
      apply top_unique
      rw [← exteriorPower.ιMulti_span_of_span A n (A ⊗[R] M) (span_one_tmul R A M), Submodule.span_le]
      rintro - ⟨v, hv, rfl⟩
      have h (i : Fin n) : v i ∈ Set.range (fun m : M ↦ (1 : A) ⊗ₜ[R] m) :=
        hv (Set.mem_range_self i)
      choose w hw using h
      refine ⟨(1 : A) ⊗ₜ[R] exteriorPower.ιMulti R n w, ?_⟩
      rw [exteriorPowerBaseChangeLinear_tmul, one_smul, funext hw])

@[simp] theorem exteriorPowerBaseChange_tmul_ιMulti (n : ℕ) (a : A) (v : Fin n → M) :
    exteriorPowerBaseChange R A M n (a ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      a • exteriorPower.ιMulti A n (fun i ↦ (1 : A) ⊗ₜ[R] v i) :=
  exteriorPowerBaseChangeLinear_tmul R A M n a v

end QtSelection.Algebra
