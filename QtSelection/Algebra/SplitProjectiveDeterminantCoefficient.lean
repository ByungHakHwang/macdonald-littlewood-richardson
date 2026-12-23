import QtSelection.Algebra.SplitComplexBaseChange
import QtSelection.Algebra.SplitProjectiveDeterminantExact

/-!
# Coefficient extension of a split projective determinant line
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Algebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {K M Q K' M' Q' : Type*}
  [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
  [AddCommGroup K'] [Module R K'] [Module A K'] [IsScalarTower R A K']
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [AddCommGroup Q'] [Module R Q'] [Module A Q'] [IsScalarTower R A Q']

private theorem exists_coefficient_split
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[A] K' × Q')
    (u : K →ₗ[R] K') (f : M →ₗ[R] M') (v : Q →ₗ[R] Q')
    (hu : IsBaseChange A u) (hf : IsBaseChange A f) (hv : IsBaseChange A v)
    (hi : ∀ z, f (e.symm (z, 0)) = e'.symm (u z, 0))
    (hp : ∀ z, v (e z).2 = (e' (f z)).2) :
    ∃ d : M' ≃ₗ[A] K' × Q',
      (∀ z : K × Q, f (e.symm z) = d.symm (u z.1, v z.2)) ∧
      (∀ z, d.symm (z, 0) = e'.symm (z, 0)) ∧
      (∀ z, (d z).2 = (e' z).2) := by
  let dA := splitLinearEquivBaseChange R A M K Q e
  let d := hf.equiv.symm.trans (dA.trans (hu.equiv.prodCongr hv.equiv))
  have hFull (z : K × Q) : f (e.symm z) = d.symm (u z.1, v z.2) := by
    have hu₁ : hu.equiv ((1 : A) ⊗ₜ[R] z.1) = u z.1 := by simp [IsBaseChange.equiv_tmul]
    have hv₁ : hv.equiv ((1 : A) ⊗ₜ[R] z.2) = v z.2 := by simp [IsBaseChange.equiv_tmul]
    rw [← hu₁, ← hv₁]
    change f (e.symm z) = hf.equiv (dA.symm
      (hu.equiv.symm (hu.equiv ((1 : A) ⊗ₜ[R] z.1)),
        hv.equiv.symm (hv.equiv ((1 : A) ⊗ₜ[R] z.2))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      splitLinearEquivBaseChange_symm_tmul, IsBaseChange.equiv_tmul, one_smul]
  refine ⟨d, hFull, ?_, ?_⟩
  · let i := LinearMap.inl A K' Q'
    have h : d.symm.toLinearMap.comp i = e'.symm.toLinearMap.comp i := by
      apply hu.algHom_ext
      intro z
      change d.symm (u z, 0) = e'.symm (u z, 0)
      rw [← map_zero v, ← hFull (z, 0), hi, map_zero]
    exact fun z ↦ LinearMap.congr_fun h z
  · let p := LinearMap.snd A K' Q'
    have h : p.comp d.toLinearMap = p.comp e'.toLinearMap := by
      apply hf.algHom_ext
      intro z
      change (d (f z)).2 = (e' (f z)).2
      have hz := congrArg (fun a ↦ (d a).2) (hFull (e z))
      change (d (f (e.symm (e z)))).2 = (d (d.symm (u (e z).1, v (e z).2))).2 at hz
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] at hz
      exact hz.trans (hp z)
    exact fun z ↦ LinearMap.congr_fun h z

variable [Module.Finite R K] [Module.Projective R K] [Module.Finite R Q] [Module.Projective R Q]
  [Module.Finite A K'] [Module.Projective A K'] [Module.Finite A Q'] [Module.Projective A Q']
  {n m : ℕ}

/-- A split projective determinant commutes with coefficient extension along
an exact-sequence comparison, without agreement of the chosen sections. -/
theorem splitProjectiveDeterminantEquiv_coefficient_of_exact
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[A] K' × Q')
    (hK : ∀ x : PrimeSpectrum R, Module.rankAtStalk K x = n)
    (hQ : ∀ x : PrimeSpectrum R, Module.rankAtStalk Q x = m)
    (hK' : ∀ x : PrimeSpectrum A, Module.rankAtStalk K' x = n)
    (hQ' : ∀ x : PrimeSpectrum A, Module.rankAtStalk Q' x = m)
    (u : K →ₗ[R] K') (f : M →ₗ[R] M') (v : Q →ₗ[R] Q')
    (hu : IsBaseChange A u) (hf : IsBaseChange A f) (hv : IsBaseChange A v)
    (hi : ∀ z, f (e.symm (z, 0)) = e'.symm (u z, 0))
    (hp : ∀ z, v (e z).2 = (e' (f z)).2)
    (x : (⋀[R]^n K) ⊗[R] (⋀[R]^m Q)) :
    splitProjectiveDeterminantEquiv e' hK' hQ'
        (tensorCoefficientMap (A := A) (exteriorCoefficientMap (A := A) n u)
          (exteriorCoefficientMap (A := A) m v) x) =
      exteriorCoefficientMap (A := A) (n + m) f (splitProjectiveDeterminantEquiv e hK hQ x) := by
  obtain ⟨d, hd, hi', hp'⟩ := exists_coefficient_split e e' u f v hu hf hv hi hp
  rw [← splitProjectiveDeterminantEquiv_eq_of_exact d e' hK' hQ' hi' hp']
  exact splitDeterminantLineMap_coefficient e d u f v hd x

/-- The inverse split line identification commutes with the same extension. -/
theorem splitProjectiveDeterminantEquiv_symm_coefficient_of_exact
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[A] K' × Q')
    (hK : ∀ x : PrimeSpectrum R, Module.rankAtStalk K x = n)
    (hQ : ∀ x : PrimeSpectrum R, Module.rankAtStalk Q x = m)
    (hK' : ∀ x : PrimeSpectrum A, Module.rankAtStalk K' x = n)
    (hQ' : ∀ x : PrimeSpectrum A, Module.rankAtStalk Q' x = m)
    (u : K →ₗ[R] K') (f : M →ₗ[R] M') (v : Q →ₗ[R] Q')
    (hu : IsBaseChange A u) (hf : IsBaseChange A f) (hv : IsBaseChange A v)
    (hi : ∀ z, f (e.symm (z, 0)) = e'.symm (u z, 0))
    (hp : ∀ z, v (e z).2 = (e' (f z)).2)
    (x : ⋀[R]^(n + m) M) :
    (splitProjectiveDeterminantEquiv e' hK' hQ').symm (exteriorCoefficientMap (A := A) (n + m) f x) =
      tensorCoefficientMap (A := A) (exteriorCoefficientMap (A := A) n u)
        (exteriorCoefficientMap (A := A) m v) ((splitProjectiveDeterminantEquiv e hK hQ).symm x) := by
  apply (splitProjectiveDeterminantEquiv e' hK' hQ').injective
  rw [LinearEquiv.apply_symm_apply,
    splitProjectiveDeterminantEquiv_coefficient_of_exact e e' hK hQ hK' hQ' u f v hu hf hv hi hp,
    LinearEquiv.apply_symm_apply]

end QtSelection.Algebra
