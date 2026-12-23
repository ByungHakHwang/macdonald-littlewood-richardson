import QtSelection.Algebra.QuotientLineBaseChange
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The determinant of a split exact sequence with projective summands
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Algebra

variable {R : Type*} [CommRing R] {K Q M : Type*}
  [AddCommGroup K] [Module R K] [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]

section Coefficients

variable (A : Type*) [CommRing A] [Algebra R A] {n m : ℕ}

/-- Extension of scalars on the two source factors of a split determinant. -/
def splitDeterminantSourceBaseChange :
    A ⊗[R] ((⋀[R]^n K) ⊗[R] (⋀[R]^m Q)) ≃ₗ[A]
      (⋀[A]^n (A ⊗[R] K)) ⊗[A] (⋀[A]^m (A ⊗[R] Q)) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R A _ _).trans
    (TensorProduct.congr (exteriorPowerBaseChange R A K n) (exteriorPowerBaseChange R A Q m))

/-- Base change commutes with the split exterior map before requiring that
it is an isomorphism. -/
theorem splitDeterminantLineMap_baseChange (e : M ≃ₗ[R] K × Q) :
    (exteriorPowerBaseChange R A M (n + m)).toLinearMap.comp
        ((splitDeterminantLineMap n m e).baseChange A) =
      (splitDeterminantLineMap n m (splitLinearEquivBaseChange R A M K Q e)).comp
        (splitDeterminantSourceBaseChange (R := R) (K := K) (Q := Q) (n := n) (m := m) A).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a t
  let f := (exteriorPowerBaseChange R A M (n + m)).toLinearMap.comp
    ((splitDeterminantLineMap n m e).baseChange A)
  let g := (splitDeterminantLineMap n m (splitLinearEquivBaseChange R A M K Q e)).comp
    (splitDeterminantSourceBaseChange (R := R) (K := K) (Q := Q) (n := n) (m := m) A).toLinearMap
  change f (a ⊗ₜ[R] t) = g (a ⊗ₜ[R] t)
  have ht : a ⊗ₜ[R] t = a • ((1 : A) ⊗ₜ[R] t) := by simp [TensorProduct.smul_tmul']
  rw [ht, map_smul, map_smul]
  congr 1
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simpa only [f, g, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      splitDeterminantSourceBaseChange, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul] using
      splitDeterminantLineMap_baseChange_tmul R A M K Q e x y
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

end Coefficients

private theorem finrank_tensor_atPrime {N : Type*} [AddCommGroup N] [Module R N]
    (x : PrimeSpectrum R) :
    Module.finrank (Localization.AtPrime x.asIdeal) (Localization.AtPrime x.asIdeal ⊗[R] N) =
      Module.rankAtStalk N x :=
  (Module.rankAtStalk_eq_finrank_tensorProduct x).symm

variable [Module.Finite R K] [Module.Projective R K] [Module.Finite R Q] [Module.Projective R Q]
  {n m : ℕ}

/-- A split sequence of finite projective summands with constant ranks
gives an invertible split exterior map. -/
theorem splitDeterminantLineMap_bijective_of_projective
    (e : M ≃ₗ[R] K × Q)
    (hK : ∀ x : PrimeSpectrum R, Module.rankAtStalk K x = n)
    (hQ : ∀ x : PrimeSpectrum R, Module.rankAtStalk Q x = m) :
    Function.Bijective (splitDeterminantLineMap n m e) := by
  let F := splitDeterminantLineMap n m e
  apply bijective_of_localized_maximal F
  intro J hJ
  let x : PrimeSpectrum R := ⟨J, inferInstance⟩
  let A := Localization.AtPrime J
  let _ : Module.Free A (A ⊗[R] K) := Module.free_of_flat_of_isLocalRing
  let _ : Module.Free A (A ⊗[R] Q) := Module.free_of_flat_of_isLocalRing
  let bK : Basis (Fin n) A (A ⊗[R] K) := Module.finBasisOfFinrankEq A _
    ((finrank_tensor_atPrime x).trans (hK x))
  let bQ : Basis (Fin m) A (A ⊗[R] Q) := Module.finBasisOfFinrankEq A _
    ((finrank_tensor_atPrime x).trans (hQ x))
  let X := (⋀[R]^n K) ⊗[R] (⋀[R]^m Q)
  let Y := ⋀[R]^(n + m) M
  let iX := TensorProduct.mk R A X 1
  let iY := TensorProduct.mk R A Y 1
  let S := splitDeterminantSourceBaseChange (R := R) (K := K) (Q := Q) (n := n) (m := m) A
  let T := exteriorPowerBaseChange R A M (n + m)
  let FA := splitDeterminantLineEquiv bK bQ (splitLinearEquivBaseChange R A M K Q e)
  have he : F.baseChange A = (S.trans (FA.trans T.symm)).toLinearMap := by
    apply LinearMap.ext
    intro z
    apply T.injective
    change T (F.baseChange A z) = T (T.symm (FA (S z)))
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun (splitDeterminantLineMap_baseChange A e) z
  have hmap : IsLocalizedModule.map J.primeCompl iX iY F =
      (F.baseChange A).restrictScalars R := by
    apply IsLocalizedModule.ext J.primeCompl iX (IsLocalizedModule.map_units iY)
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, IsLocalizedModule.map_apply]
    change (1 : A) ⊗ₜ[R] F z = F.baseChange A ((1 : A) ⊗ₜ[R] z)
    rw [LinearMap.baseChange_tmul]
  apply (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective iX iY).mp
  rw [hmap, LinearMap.coe_restrictScalars, he]
  exact (S.trans (FA.trans T.symm)).bijective

/-- The determinant isomorphism of a split exact sequence with finite
projective constant-rank summands. -/
def splitProjectiveDeterminantEquiv (e : M ≃ₗ[R] K × Q)
    (hK : ∀ x : PrimeSpectrum R, Module.rankAtStalk K x = n)
    (hQ : ∀ x : PrimeSpectrum R, Module.rankAtStalk Q x = m) :
    (⋀[R]^n K) ⊗[R] (⋀[R]^m Q) ≃ₗ[R] ⋀[R]^(n + m) M :=
  LinearEquiv.ofBijective (splitDeterminantLineMap n m e)
    (splitDeterminantLineMap_bijective_of_projective e hK hQ)

@[simp]
theorem splitProjectiveDeterminantEquiv_toLinearMap (e : M ≃ₗ[R] K × Q)
    (hK : ∀ x : PrimeSpectrum R, Module.rankAtStalk K x = n)
    (hQ : ∀ x : PrimeSpectrum R, Module.rankAtStalk Q x = m) :
    (splitProjectiveDeterminantEquiv e hK hQ).toLinearMap = splitDeterminantLineMap n m e :=
  rfl

end QtSelection.Algebra
