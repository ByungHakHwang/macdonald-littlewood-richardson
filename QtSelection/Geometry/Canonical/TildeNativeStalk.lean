import QtSelection.Geometry.Canonical.SchemeModuleDualHom
import QtSelection.Geometry.Canonical.SchemeModuleNativeStalk

/-!
# Scalar extension to the actual stalk of an associated module sheaf
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (x : PrimeSpectrum R)

instance specNativeStalkAlgebra : Algebra R ((Spec R).presheaf.stalk x) :=
  StructureSheaf.stalkAlgebra R x

instance specNativeStalkLocalization : IsLocalization x.asIdeal.primeCompl ((Spec R).presheaf.stalk x) :=
  inferInstanceAs (IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk x) x.asIdeal)

instance : Module R (schemeModuleStalk (tilde M) x) :=
  inferInstanceAs (Module R ((tilde M).presheaf.stalk x))

instance : IsScalarTower R ((Spec R).presheaf.stalk x) (schemeModuleStalk (tilde M) x) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)

/-- The original module maps to the literal stalk of its associated sheaf
by coefficient extension along the actual structure stalk algebra. -/
theorem tildeNativeStalk_isBaseChange :
    IsBaseChange ((Spec R).presheaf.stalk x)
      (show M →ₗ[R] schemeModuleStalk (tilde M) x from (tilde.toStalk M x).hom) := by
  let f : M →ₗ[R] schemeModuleStalk (tilde M) x := (tilde.toStalk M x).hom
  let _ : IsLocalizedModule x.asIdeal.primeCompl f := inferInstanceAs
    (IsLocalizedModule x.asIdeal.primeCompl (tilde.toStalk M x).hom)
  exact IsLocalizedModule.isBaseChange x.asIdeal.primeCompl ((Spec R).presheaf.stalk x) f

/-- The actual module stalk of an associated sheaf is a scalar extension of
the original module. -/
def tildeNativeStalkEquiv :
    ((Spec R).presheaf.stalk x) ⊗[R] M ≃ₗ[(Spec R).presheaf.stalk x] schemeModuleStalk (tilde M) x :=
  (tildeNativeStalk_isBaseChange M x).equiv

@[simp] theorem tildeNativeStalkEquiv_tmul (r : (Spec R).presheaf.stalk x) (m : M) :
    tildeNativeStalkEquiv M x (r ⊗ₜ[R] m) = r •
      schemeModuleStalkGerm (tilde M) x ⊤ trivial (tilde.toOpen M ⊤ m) :=
  (tildeNativeStalk_isBaseChange M x).equiv_tmul _ _

set_option maxHeartbeats 1000000 in
/-- On scalar extensions of actual module generators, the stalk of a map
of associated sheaves is the extended linear map. -/
theorem tildeNativeStalkMap_tmul {N : ModuleCat.{u} R} (f : M ⟶ N)
    (r : (Spec R).presheaf.stalk x) (m : M) :
    schemeModuleStalkMap x (tilde.map f) (tildeNativeStalkEquiv M x (r ⊗ₜ[R] m)) =
      tildeNativeStalkEquiv N x (r ⊗ₜ[R] f m) := by
  rw [tildeNativeStalkEquiv_tmul, tildeNativeStalkEquiv_tmul]
  have h := (schemeModuleStalkMap x (tilde.map f)).hom.map_smul r
    (schemeModuleStalkGerm (tilde M) x ⊤ trivial (tilde.toOpen M ⊤ m))
  refine h.trans (congrArg (r • ·) ?_)
  have hc : (tilde.map f).app ⊤ (tilde.toOpen M ⊤ m) = tilde.toOpen N ⊤ (f m) := by
    exact congr($(tilde.toOpen_map_app f (⊤ : (Spec R).Opens)) m)
  exact (schemeModuleStalkMap_germ x (tilde.map f) ⊤ trivial (tilde.toOpen M ⊤ m)).trans
    (congrArg (schemeModuleStalkGerm (tilde N) x ⊤ trivial) hc)

end QtSelection.Geometry.Canonical
