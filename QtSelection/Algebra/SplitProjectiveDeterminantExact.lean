import QtSelection.Algebra.SplitProjectiveDeterminant
import QtSelection.Algebra.SplitComplexDeterminantNaturality

/-!
# Independence of splitting for projective determinant lines
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Algebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {K Q M : Type*}
  [AddCommGroup K] [Module R K] [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]

private theorem baseChangedSplit_sameInclusion (e e' : M ≃ₗ[R] K × Q)
    (h : ∀ x, e.symm (x, 0) = e'.symm (x, 0)) :
    ∀ x : A ⊗[R] K, (splitLinearEquivBaseChange R A M K Q e).symm (x, 0) =
      (splitLinearEquivBaseChange R A M K Q e').symm (x, 0) := by
  let i := LinearMap.inl A (A ⊗[R] K) (A ⊗[R] Q)
  let a := (splitLinearEquivBaseChange R A M K Q e).symm.toLinearMap.comp i
  let b := (splitLinearEquivBaseChange R A M K Q e').symm.toLinearMap.comp i
  have he : a = b := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c y
    change (splitLinearEquivBaseChange R A M K Q e).symm (c ⊗ₜ[R] y, 0) =
      (splitLinearEquivBaseChange R A M K Q e').symm (c ⊗ₜ[R] y, 0)
    rw [← TensorProduct.tmul_zero (R := R) Q c, splitLinearEquivBaseChange_symm_tmul,
      splitLinearEquivBaseChange_symm_tmul, h]
  exact fun x ↦ LinearMap.congr_fun he x

private theorem baseChangedSplit_sameProjection (e e' : M ≃ₗ[R] K × Q)
    (h : ∀ x, (e x).2 = (e' x).2) :
    ∀ x : A ⊗[R] M, (splitLinearEquivBaseChange R A M K Q e x).2 =
      (splitLinearEquivBaseChange R A M K Q e' x).2 := by
  let p := LinearMap.snd A (A ⊗[R] K) (A ⊗[R] Q)
  let a := p.comp (splitLinearEquivBaseChange R A M K Q e).toLinearMap
  let b := p.comp (splitLinearEquivBaseChange R A M K Q e').toLinearMap
  have he : a = b := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c x
    change (splitLinearEquivBaseChange R A M K Q e (c ⊗ₜ[R] x)).2 =
      (splitLinearEquivBaseChange R A M K Q e' (c ⊗ₜ[R] x)).2
    simp only [splitLinearEquivBaseChange, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      TensorProduct.prodRight_tmul, h]
  exact fun x ↦ LinearMap.congr_fun he x

variable [Module.Finite R K] [Module.Projective R K] [Module.Finite R Q] [Module.Projective R Q]
  {n m : ℕ}

/-- The determinant map of finite projective constant-rank summands is
independent of the chosen section of the split sequence. -/
theorem splitProjectiveDeterminantEquiv_eq_of_exact
    (e e' : M ≃ₗ[R] K × Q)
    (hK : ∀ x : PrimeSpectrum R, Module.rankAtStalk K x = n)
    (hQ : ∀ x : PrimeSpectrum R, Module.rankAtStalk Q x = m)
    (hi : ∀ x, e.symm (x, 0) = e'.symm (x, 0))
    (hp : ∀ x, (e x).2 = (e' x).2) :
    splitProjectiveDeterminantEquiv e hK hQ = splitProjectiveDeterminantEquiv e' hK hQ := by
  apply LinearEquiv.toLinearMap_injective
  change splitDeterminantLineMap n m e = splitDeterminantLineMap n m e'
  apply LinearMap.ext
  intro z
  let Y := ⋀[R]^(n + m) M
  let L (J : Ideal R) [J.IsMaximal] := Localization.AtPrime J ⊗[R] ↥Y
  let l (J : Ideal R) [J.IsMaximal] := TensorProduct.mk R (Localization.AtPrime J) ↥Y 1
  apply Module.eq_of_localization_maximal L l
  intro J hJ
  let Aₚ := Localization.AtPrime J
  let x : PrimeSpectrum R := ⟨J, inferInstance⟩
  let _ : Module.Free Aₚ (Aₚ ⊗[R] K) := Module.free_of_flat_of_isLocalRing
  let _ : Module.Free Aₚ (Aₚ ⊗[R] Q) := Module.free_of_flat_of_isLocalRing
  let bK : Basis (Fin n) Aₚ (Aₚ ⊗[R] K) := Module.finBasisOfFinrankEq Aₚ _
    ((Module.rankAtStalk_eq_finrank_tensorProduct (M := K) x).symm.trans (hK x))
  let bQ : Basis (Fin m) Aₚ (Aₚ ⊗[R] Q) := Module.finBasisOfFinrankEq Aₚ _
    ((Module.rankAtStalk_eq_finrank_tensorProduct (M := Q) x).symm.trans (hQ x))
  let eA := splitLinearEquivBaseChange R Aₚ M K Q e
  let eA' := splitLinearEquivBaseChange R Aₚ M K Q e'
  have he : splitDeterminantLineMap n m eA = splitDeterminantLineMap n m eA' :=
    splitDeterminantLineMap_eq bK bQ eA eA'
      (baseChangedSplit_sameInclusion e e' hi) (baseChangedSplit_sameProjection e e' hp)
  apply (exteriorPowerBaseChange R Aₚ M (n + m)).injective
  have hf₁ := LinearMap.congr_fun (splitDeterminantLineMap_baseChange Aₚ e) ((1 : Aₚ) ⊗ₜ[R] z)
  have hf₂ := LinearMap.congr_fun (splitDeterminantLineMap_baseChange Aₚ e') ((1 : Aₚ) ⊗ₜ[R] z)
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap] at hf₁ hf₂
  change exteriorPowerBaseChange R Aₚ M (n + m) ((1 : Aₚ) ⊗ₜ[R] splitDeterminantLineMap n m e z) =
    exteriorPowerBaseChange R Aₚ M (n + m) ((1 : Aₚ) ⊗ₜ[R] splitDeterminantLineMap n m e' z)
  exact hf₁.trans ((LinearMap.congr_fun he _).trans hf₂.symm)

section Naturality

variable {K' Q' M' : Type*} [AddCommGroup K'] [Module R K']
  [AddCommGroup Q'] [Module R Q'] [AddCommGroup M'] [Module R M']
  [Module.Finite R K'] [Module.Projective R K'] [Module.Finite R Q'] [Module.Projective R Q']

/-- An isomorphism of short exact sequences acts naturally on projective
determinant lines, even when the sections are chosen independently. -/
theorem splitProjectiveDeterminantEquiv_natural_of_exact
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[R] K' × Q')
    (hK : ∀ x : PrimeSpectrum R, Module.rankAtStalk K x = n)
    (hQ : ∀ x : PrimeSpectrum R, Module.rankAtStalk Q x = m)
    (hK' : ∀ x : PrimeSpectrum R, Module.rankAtStalk K' x = n)
    (hQ' : ∀ x : PrimeSpectrum R, Module.rankAtStalk Q' x = m)
    (a : K ≃ₗ[R] K') (b : M ≃ₗ[R] M') (c : Q ≃ₗ[R] Q')
    (hi : ∀ z, b (e.symm (z, 0)) = e'.symm (a z, 0))
    (hp : ∀ z, c (e z).2 = (e' (b z)).2)
    (z : (⋀[R]^n K) ⊗[R] (⋀[R]^m Q)) :
    exteriorPower.map (n + m) b.toLinearMap (splitProjectiveDeterminantEquiv e hK hQ z) =
      splitProjectiveDeterminantEquiv e' hK' hQ'
        (TensorProduct.map (exteriorPower.map n a.toLinearMap) (exteriorPower.map m c.toLinearMap) z) := by
  let t := b.symm ≪≫ₗ e ≪≫ₗ a.prodCongr c
  have ht₁ (x : K') : t.symm (x, 0) = e'.symm (x, 0) := by
    change b (e.symm (a.symm x, c.symm 0)) = _
    rw [map_zero, hi, a.apply_symm_apply]
  have ht₂ (x : M') : (t x).2 = (e' x).2 := by
    change c (e (b.symm x)).2 = _
    rw [hp, b.apply_symm_apply]
  have hcomp : b.toLinearMap.comp e.symm.toLinearMap =
      t.symm.toLinearMap.comp (a.toLinearMap.prodMap c.toLinearMap) := by
    apply LinearMap.ext
    intro x
    change b (e.symm x) = b (e.symm ((a.prodCongr c).symm ((a.prodCongr c) x)))
    rw [LinearEquiv.symm_apply_apply]
  rw [← splitProjectiveDeterminantEquiv_eq_of_exact t e' hK' hQ' ht₁ ht₂]
  exact LinearMap.congr_fun
    (splitDeterminantLineMap_natural n m e t a.toLinearMap b.toLinearMap c.toLinearMap hcomp) z

end Naturality

end QtSelection.Algebra
