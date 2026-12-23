import QtSelection.Geometry.Character.PointConormalLocalizingMaps

/-!
# Equivariant localization of a point conormal fibre
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

variable {K A B A' B' : Type u} [Field K] [CommRing A] [CommRing B]
  [CommRing A'] [CommRing B'] [Algebra K A] [Algebra K B] [Algebra K A'] [Algebra K B']
  [Algebra A A'] [Algebra B B'] [IsScalarTower K A A'] [IsScalarTower K B B']

/-- The intrinsic conormal fibre comparison preserves the action of a
pointed automorphism and its extension to the local algebras. -/
theorem exists_pointConormalFiberEquiv_of_equivariant_localizing_maps
    (f : A →ₐ[K] B) (g : A' →ₐ[K] B') (e : B →ₐ[K] K) (e' : B' →ₐ[K] K)
    (hComm : g.toRingHom.comp (algebraMap A A') = (algebraMap B B').comp f.toRingHom)
    (M : Submonoid A) (N : Submonoid B) [IsLocalization M A'] [IsLocalization N B']
    (hMN : M.map f.toRingHom = N)
    (hPoint : (e'.comp g).comp (IsScalarTower.toAlgHom K A A') = e.comp f)
    (σ : A ≃ₐ[K] A) (σ' : A' ≃ₐ[K] A')
    (hσ : (e.comp f).comp σ.toAlgHom = e.comp f)
    (hσ' : (e'.comp g).comp σ'.toAlgHom = e'.comp g)
    (hI : ∀ x, f (σ x) = 0 ↔ f x = 0)
    (hI' : ∀ x, g (σ' x) = 0 ↔ g x = 0)
    (hScale : ∀ x : A, algebraMap A A' (σ x) = σ' (algebraMap A A' x)) :
    ∃ w : PointConormalFiber f e ≃ₗ[K] PointConormalFiber g e',
      w.toLinearMap.comp (pointConormalAutomorphism σ hσ hI).toLinearMap =
        (pointConormalAutomorphism σ' hσ' hI').toLinearMap.comp w.toLinearMap := by
  obtain ⟨w, hw⟩ := exists_pointConormalFiberEquiv_of_localizing_maps f g e e' hComm M N hMN hPoint
  refine ⟨w, ?_⟩
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  let : Algebra A' K := (e'.comp g).toRingHom.toAlgebra
  apply TensorProduct.AlgebraTensorModule.ext
  intro c x
  change w (pointConormalAutomorphism σ hσ hI (c ⊗ₜ[A] x)) =
    pointConormalAutomorphism σ' hσ' hI' (w (c ⊗ₜ[A] x))
  rw [pointConormalAutomorphism_tmul, hw, hw, pointConormalAutomorphism_tmul]
  apply congrArg (fun z : RingHom.ker g.toRingHom ↦ c ⊗ₜ[A'] z)
  exact Subtype.ext (hScale x)

end QtSelection.Geometry.Character
