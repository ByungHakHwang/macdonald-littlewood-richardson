import QtSelection.Algebra.EtaleTangent
import QtSelection.Geometry.Character.PointConormalNaturality
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Transporting ambient tangent coordinates through a localization

A formally étale ring map gives a linear equivalence of pointed derivations.
The equivalence is restriction along the specified map and preserves the
geometric interpretation as a morphism from the dual numbers.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open TraceBridge

universe u

section Etale

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]
variable (f : A →ₐ[K] B) (hf : f.toRingHom.FormallyEtale)
  (p : A →ₐ[K] K) (p' : B →ₐ[K] K) (hp : p'.comp f = p)

/-- Formally étale restriction identifies the two point tangent spaces. -/
def pointDerivationEquivOfFormallyEtaleHom : PointDerivation p' ≃ₗ[K] PointDerivation p := by
  subst p
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : Algebra B K := p'.toRingHom.toAlgebra
  letI : Algebra A K := (p'.comp f).toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  letI : IsScalarTower K A K := IsScalarTower.of_algebraMap_eq fun x ↦ ((p'.comp f).commutes x).symm
  letI : IsScalarTower K B K := IsScalarTower.of_algebraMap_eq fun x ↦ (p'.commutes x).symm
  letI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.FormallyEtale A B := hf
  exact pointedDerivationEquivOfFormallyEtale K A B

@[simp] theorem pointDerivationEquivOfFormallyEtaleHom_apply
    (D : PointDerivation p') (x : A) :
    pointDerivationEquivOfFormallyEtaleHom f hf p p' hp D x = D (f x) := by
  subst p
  unfold pointDerivationEquivOfFormallyEtaleHom
  erw [pointedDerivationEquivOfFormallyEtale_apply]
  rfl

/-- The tangent equivalence is the same linear restriction map used in
the conormal pairing. -/
theorem pointDerivationEquivOfFormallyEtaleHom_toLinearMap :
    (pointDerivationEquivOfFormallyEtaleHom f hf p p' hp).toLinearMap =
      pullbackPointDerivation f hp := by
  apply LinearMap.ext
  intro D
  let : Algebra A K := p.toRingHom.toAlgebra
  apply Derivation.ext
  intro x
  rw [LinearEquiv.coe_coe, pointDerivationEquivOfFormallyEtaleHom_apply,
    pullbackPointDerivation_apply]

/-- The derivation equivalence represents composition of the associated
dual-number point with the affine map. -/
theorem dualPointOfDerivation_formallyEtaleHom (D : PointDerivation p') :
    dualPointOfDerivation p (pointDerivationEquivOfFormallyEtaleHom f hf p p' hp D) =
      (dualPointOfDerivation p' D).comp f := by
  apply AlgHom.ext
  intro x
  apply TrivSqZeroExt.ext
  · exact (AlgHom.congr_fun hp x).symm
  · exact pointDerivationEquivOfFormallyEtaleHom_apply f hf p p' hp D x

/-- Every localization is formally étale as a ring map. -/
theorem formallyEtale_toAlgHom_of_isLocalization
    [Algebra A B] [IsScalarTower K A B] (S : Submonoid A) [IsLocalization S B] :
    (IsScalarTower.toAlgHom K A B).toRingHom.FormallyEtale :=
  RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isLocalization S)

variable {V : Type u} [AddCommGroup V] [Module K V] {X : Scheme.{u}}

/-- The same geometric tangent coordinates apply after passing to any
compatible localization or formally étale neighborhood. -/
theorem geometricPointDerivationEquiv_formallyEtaleHom
    (τ : PointDerivation p ≃ₗ[K] V) (i : Spec (CommRingCat.of A) ⟶ X)
    (g : V → (Spec (CommRingCat.of (DualNumber K)) ⟶ X))
    (hτ : ∀ D : PointDerivation p,
      Spec.map (CommRingCat.ofHom (dualPointOfDerivation p D).toRingHom) ≫ i = g (τ D))
    (D : PointDerivation p') :
    Spec.map (CommRingCat.ofHom (dualPointOfDerivation p' D).toRingHom) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ i =
      g (((pointDerivationEquivOfFormallyEtaleHom f hf p p' hp).trans τ) D) := by
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((dualPointOfDerivation p' D).comp f).toRingHom) ≫ i = _
  rw [← dualPointOfDerivation_formallyEtaleHom f hf p p' hp D, hτ, LinearEquiv.trans_apply]

end Etale

section Conormal

variable {K A B A' B' W : Type u} [Field K] [CommRing A] [CommRing B]
  [CommRing A'] [CommRing B'] [Algebra K A] [Algebra K B] [Algebra K A'] [Algebra K B']
  [AddCommGroup W] [Module K W]
variable {f : A →ₐ[K] B} {e : B →ₐ[K] K} {f' : A' →ₐ[K] B'} {e' : B' →ₐ[K] K}
variable (a : A →ₐ[K] A') (ha : a.toRingHom.FormallyEtale)
  (hp : (e'.comp f').comp a = e.comp f) (hi : ∀ x : RingHom.ker f.toRingHom, f' (a x) = 0)
  (V : Submodule K W) (τ : PointDerivation (e.comp f) ≃ₗ[K] W)

/-- A conormal base-change equivalence carries the evaluation formula to
the localized pointed tangent coordinates. -/
theorem conormalComparison_formallyEtaleHom_tmul
    (c : PointConormalFiber f e ≃ₗ[K] Module.Dual K (W ⧸ V))
    (hc : ∀ (D : PointDerivation (e.comp f)) (s : K) (x : RingHom.ker f.toRingHom),
      let : Algebra A K := (e.comp f).toRingHom.toAlgebra
      c (s ⊗ₜ[A] x) (V.mkQ (τ D)) = s * D x)
    (w : PointConormalFiber f e ≃ₗ[K] PointConormalFiber f' e')
    (hw : ∀ (s : K) (x : RingHom.ker f.toRingHom),
      let : Algebra A K := (e.comp f).toRingHom.toAlgebra
      let : Algebra A' K := (e'.comp f').toRingHom.toAlgebra
      w (s ⊗ₜ[A] x) = s ⊗ₜ[A'] (⟨a x, hi x⟩ : RingHom.ker f'.toRingHom))
    (D : PointDerivation (e'.comp f')) (s : K) (x : RingHom.ker f'.toRingHom) :
    let : Algebra A' K := (e'.comp f').toRingHom.toAlgebra
    (w.symm.trans c) (s ⊗ₜ[A'] x)
      (V.mkQ (((pointDerivationEquivOfFormallyEtaleHom a ha (e.comp f) (e'.comp f') hp).trans τ) D)) =
      s * D x := by
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  let : Algebra A' K := (e'.comp f').toRingHom.toAlgebra
  let d := pointDerivationEquivOfFormallyEtaleHom a ha (e.comp f) (e'.comp f') hp D
  have hd : pullbackPointDerivation a hp D = d :=
    (DFunLike.congr_fun (pointDerivationEquivOfFormallyEtaleHom_toLinearMap a ha
      (e.comp f) (e'.comp f') hp) D).symm
  have hmap : w.toLinearMap = mapPointConormalFiber a hp hi := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro t y
    rw [LinearEquiv.coe_coe, hw, mapPointConormalFiber_tmul]
  have hpair : (Module.Dual.eval K (W ⧸ V) (V.mkQ (τ d))).comp c.toLinearMap =
      pointConormalPairing f e d := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro t y
    change c (t ⊗ₜ[A] y) (V.mkQ (τ d)) = pointConormalPairing f e d (t ⊗ₜ[A] y)
    rw [hc, pointConormalPairing_tmul]
  let z := w.symm (s ⊗ₜ[A'] x)
  have hNat := DFunLike.congr_fun (pointConormalPairing_pullback a hp hi D) z
  rw [hd, ← hmap, LinearMap.dualMap_apply, LinearEquiv.coe_coe] at hNat
  change c z (V.mkQ (τ d)) = _
  calc
    _ = pointConormalPairing f e d z := DFunLike.congr_fun hpair z
    _ = pointConormalPairing f' e' D (w z) := hNat
    _ = s * D x := by rw [show w z = s ⊗ₜ[A'] x from w.apply_symm_apply _,
        pointConormalPairing_tmul]

end Conormal

end QtSelection.Geometry.Character
