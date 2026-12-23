import QtSelection.Geometry.Canonical.AffineDualPushforward
import QtSelection.Geometry.Canonical.SchemeModuleNativeStalkOpenRestriction
import QtSelection.Geometry.Canonical.TildeNativeStalk
import QtSelection.Geometry.Cohomology.OpenImmersionPushforwardBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Stalks of finite flat structure direct images
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

local notation "P" => Functor.obj (Scheme.Modules.pushforward p)
  (SheafOfModules.unit (Scheme.ringCatSheaf Y))

variable [IsFinite p]

/-- On an affine target open, the actual structure direct image of a finite
morphism restricts to the module associated with the affine preimage algebra. -/
def finiteStructurePushforwardAffineIso {U : X.Opens} (hU : IsAffineOpen U) :
    letI : Algebra Γ(X, U) Γ(Y, p ⁻¹ᵁ U) := (p.app U).hom.toAlgebra
    (P).restrict hU.fromSpec ≅ tilde (ModuleCat.of Γ(X, U) Γ(Y, p ⁻¹ᵁ U)) := by
  let V := p ⁻¹ᵁ U
  let R := Γ(X, U)
  let A := Γ(Y, V)
  let hV := hU.preimage p
  letI : Algebra R A := (p.app U).hom.toAlgebra
  let f := Spec.algebraMap R A
  have hcomm : hV.fromSpec ≫ p = f ≫ hU.fromSpec := by
    change hV.fromSpec ≫ p = Spec.map (p.app U) ≫ hU.fromSpec
    rw [p.app_eq_appLE (U := U)]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec p hU hV le_rfl).symm
  have hrange : hV.fromSpec.opensRange = p ⁻¹ᵁ hU.fromSpec.opensRange := by
    rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec]
  exact (Cohomology.pushforwardRestrictIsoOfOpenSquare p f hU.fromSpec hV.fromSpec hcomm hrange).app
      (SheafOfModules.unit Y.ringCatSheaf) ≪≫
    (Scheme.Modules.pushforward f).mapIso (Scheme.Modules.restrictUnitIso hV.fromSpec) ≪≫
    affinePushforwardUnitIsoTilde R A

variable [Flat p]

/-- A finite flat morphism has a finite free structure direct-image stalk
over the literal local ring of its target at every point. -/
theorem finiteFreeStalk_finiteFlatStructurePushforward (x : X) :
    Module.Finite (X.presheaf.stalk x) (schemeModuleStalk P x) ∧
      Module.Free (X.presheaf.stalk x) (schemeModuleStalk P x) := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have hxRange : x ∈ Set.range hU.fromSpec := by
    change x ∈ hU.fromSpec.opensRange
    rwa [IsAffineOpen.opensRange_fromSpec]
  obtain ⟨y, rfl⟩ := hxRange
  let R := Γ(X, U)
  let A := Γ(Y, p ⁻¹ᵁ U)
  let T := (Spec R).presheaf.stalk y
  let : Algebra R A := (p.app U).hom.toAlgebra
  let : Module.Finite R A := p.finite_app U hU
  let : Module.Flat R A := by
    change (p.app U).hom.Flat
    rw [p.app_eq_appLE (U := U)]
    exact p.flat_appLE hU (hU.preimage p) le_rfl
  let e := finiteStructurePushforwardAffineIso p hU
  let eStalk : (T ⊗[R] A) ≃ₗ[T] schemeModuleStalk ((P).restrict hU.fromSpec) y :=
    (tildeNativeStalkEquiv (ModuleCat.of R A) y).trans
      ((schemeModuleStalkFunctor (Spec R) y).mapIso e.symm).toLinearEquiv
  let : Module.Free T (T ⊗[R] A) := Module.free_of_flat_of_isLocalRing
  let b := (Module.finBasis T (T ⊗[R] A)).map eStalk
  let c := schemeModuleRestrictStalkBasis hU.fromSpec P y b
  exact ⟨Module.Finite.of_basis c, Module.Free.of_basis c⟩

end QtSelection.Geometry.Canonical
