import QtSelection.Geometry.Canonical.BasicOpenSheafComparison
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-!
# Sectionwise pairings and the tensor product of module sheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u v

variable {X : Scheme.{u}} (M N : X.Modules)

/-- The module presheaf obtained by tensoring the two section modules on every open. -/
def schemeModuleTensorPresheaf : X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj
    (R := X.presheaf) M.val N.val

/-- Tensor product of two module sheaves, formed by sheafifying the sectionwise tensor product. -/
def schemeModuleTensor : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (schemeModuleTensorPresheaf M N)

variable (pair : ∀ U : X.Opens, Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) →ₗ[Γ(X, U)] Γ(X, U))
  (hp : ∀ {U V : X.Opens} (f : op U ⟶ op V) (m : Γ(M, U)) (n : Γ(N, U)),
    pair V (M.presheaf.map f m) (N.presheaf.map f n) = X.presheaf.map f (pair U m n))

set_option backward.isDefEq.respectTransparency false in
include pair hp in
/-- A sectionwise bilinear pairing which respects restrictions defines a
morphism from the tensor-product presheaf to the structure sheaf. -/
def schemeModuleTensorPairingPresheafHom :
    schemeModuleTensorPresheaf M N ⟶ (SheafOfModules.unit X.ringCatSheaf).val := by
  refine ⟨?_, ?_⟩
  · intro U
    let p := TensorProduct.lift (pair U.unop)
    exact ModuleCat.ofHom (X := (schemeModuleTensorPresheaf M N).obj U)
      (Y := (SheafOfModules.unit X.ringCatSheaf).val.obj U) p
  · intro U V i
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    let m' : Γ(M, V.unop) := M.presheaf.map i m
    let n' : Γ(N, V.unop) := N.presheaf.map i n
    change TensorProduct.lift (pair V.unop)
        ((schemeModuleTensorPresheaf M N).map i (m ⊗ₜ[Γ(X, U.unop)] n)) =
      X.presheaf.map i (TensorProduct.lift (pair U.unop) (m ⊗ₜ[Γ(X, U.unop)] n))
    rw [show (schemeModuleTensorPresheaf M N).map i (m ⊗ₜ[Γ(X, U.unop)] n) =
      m' ⊗ₜ[Γ(X, V.unop)] n' from rfl,
      TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact hp i m n

/-- The sheaf morphism represented by a natural sectionwise pairing. -/
def schemeModuleTensorPairing : schemeModuleTensor M N ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
    (schemeModuleTensorPairingPresheafHom M N pair hp)

end QtSelection.Geometry.Canonical
