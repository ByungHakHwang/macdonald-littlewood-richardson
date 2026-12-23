import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Tensoring two modules restricted by a scalar automorphism
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

universe u


variable {R : Type u} [CommRing R] (σ : R ≃+* R)

local notation "twist" => ModuleCat.restrictScalars σ.toRingHom

local instance scalarTwistInvPair (e : R ≃+* R) :
    RingHomInvPair e.toRingHom e.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv e

local instance scalarTwistInvPairSymm (e : R ≃+* R) :
    RingHomInvPair e.symm.toRingHom e.toRingHom :=
  RingHomInvPair.symm e.toRingHom e.symm.toRingHom

private def scalarTwistUnderlyingEquiv (M : ModuleCat.{u} R) :
    (twist).obj M ≃ₛₗ[σ.toRingHom] M where
  toEquiv := Equiv.refl M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def scalarTwistTensorHom (M N : ModuleCat.{u} R) :
    (twist).obj M ⊗ (twist).obj N ⟶ (twist).obj (M ⊗ N) :=
  (ModuleCat.semilinearMapAddEquiv σ.toRingHom _ _)
    (TensorProduct.congr (scalarTwistUnderlyingEquiv σ M) (scalarTwistUnderlyingEquiv σ N)).toLinearMap

/-- Twisting the scalar action on a tensor product agrees with tensoring
the two twisted modules. -/
def scalarTwistTensorIso (M N : ModuleCat.{u} R) :
    (twist).obj (M ⊗ N) ≅ (twist).obj M ⊗ (twist).obj N := by
  let e := TensorProduct.congr (scalarTwistUnderlyingEquiv σ M) (scalarTwistUnderlyingEquiv σ N)
  let f := scalarTwistTensorHom σ M N
  have hf : Function.Bijective f.hom := e.bijective
  exact (LinearEquiv.ofBijective f.hom hf).toModuleIso.symm

@[simp]
theorem scalarTwistTensorIso_inv_tmul (M N : ModuleCat.{u} R)
    (m : (twist).obj M) (n : (twist).obj N) :
    (scalarTwistTensorIso σ M N).inv (m ⊗ₜ[R] n) = (show M from m) ⊗ₜ[R] (show N from n) :=
  rfl

@[simp]
theorem scalarTwistTensorIso_hom_tmul (M N : ModuleCat.{u} R) (m : M) (n : N) :
    (scalarTwistTensorIso σ M N).hom (m ⊗ₜ[R] n) =
      (show (twist).obj M from m) ⊗ₜ[R] (show (twist).obj N from n) := by
  let e := scalarTwistTensorIso σ M N
  apply (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id)
    (show (twist).obj (M ⊗ N) from m ⊗ₜ[R] n)
  exact h.trans (scalarTwistTensorIso_inv_tmul σ M N
    (show (twist).obj M from m) (show (twist).obj N from n)).symm

/-- The tensor twist comparison is natural in the two input modules. -/
@[reassoc]
theorem scalarTwistTensorIso_inv_naturality {M N M' N' : ModuleCat.{u} R}
    (f : M ⟶ M') (g : N ⟶ N') :
    ((twist).map f ⊗ₘ (twist).map g) ≫ (scalarTwistTensorIso σ M' N').inv =
      (scalarTwistTensorIso σ M N).inv ≫ (twist).map (f ⊗ₘ g) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m n
  rfl

@[reassoc]
theorem scalarTwistTensorIso_hom_naturality {M N M' N' : ModuleCat.{u} R}
    (f : M ⟶ M') (g : N ⟶ N') :
    (twist).map (f ⊗ₘ g) ≫ (scalarTwistTensorIso σ M' N').hom =
      (scalarTwistTensorIso σ M N).hom ≫ ((twist).map f ⊗ₘ (twist).map g) := by
  rw [← cancel_mono (scalarTwistTensorIso σ M' N').inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.assoc, scalarTwistTensorIso_inv_naturality σ f g, Iso.hom_inv_id_assoc]

/-- For a fixed left factor the comparison is a natural isomorphism of
tensor functors, including the twist on the left factor. -/
def scalarTwistTensorLeftIso (M : ModuleCat.{u} R) :
    tensorLeft M ⋙ twist ≅ twist ⋙ tensorLeft ((twist).obj M) :=
  NatIso.ofComponents (scalarTwistTensorIso σ M) (fun {_ _} g ↦ by
    simpa using scalarTwistTensorIso_hom_naturality σ (𝟙 M) g)

end QtSelection.Geometry.Koszul
