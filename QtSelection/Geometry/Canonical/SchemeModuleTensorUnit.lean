import QtSelection.Geometry.Canonical.TensorPairing
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Unit comparisons for tensor product and pullback of scheme modules
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped MonoidalCategory TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}}

private abbrev nativeModulePresheaf (M : X.Modules) :
    PresheafOfModulesOfCommRing.{u} X.presheaf := M.val

/-- A comparison in the right factor induces a comparison of scheme
module tensors. -/
def schemeModuleTensorCongrRight (M : X.Modules) {N P : X.Modules} (e : N ≅ P) :
    schemeModuleTensor M N ≅ schemeModuleTensor M P :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (MonoidalCategory.whiskerLeftIso (nativeModulePresheaf M)
      ((Scheme.Modules.toPresheafOfModules X).mapIso e))

/-- The structure module is a right unit for the native scheme-module
tensor product. -/
def schemeModuleTensorUnitIso (M : X.Modules) :
    schemeModuleTensor M (SheafOfModules.unit X.ringCatSheaf) ≅ M :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso (ρ_ (nativeModulePresheaf M)) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M

/-- Pullback of the structure module is the structure module of the source. -/
def schemeModulePullbackUnitIso (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  let : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs ((Scheme.Modules.pushforward f).IsRightAdjoint)
  let O := Opens.map f.base
  let eY := (terminalIsTerminal (C := Y.Opens)).uniqueUpToIso isTerminalTop
  let eX := (terminalIsTerminal (C := X.Opens)).uniqueUpToIso isTerminalTop
  let : PreservesLimit (Functor.empty.{0} Y.Opens) O :=
    preservesTerminal_of_iso O (O.mapIso eY ≪≫ eqToIso (Opens.map_top f.base) ≪≫ eX.symm)
  let : (Opens.map f.base).Final := inferInstanceAs O.Final
  let τ := SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom
  let hτ : IsIso τ := SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal f.toRingCatSheafHom
  exact @asIso _ _ _ _ τ hτ

/-- A pure tensor of actual sections gives a section of the tensor sheaf. -/
def schemeModuleTensorSection (M N : X.Modules) (U : X.Opens)
    (m : Γ(M, U)) (n : Γ(N, U)) : Γ(schemeModuleTensor M N, U) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (schemeModuleTensorPresheaf M N)).app (op U) (m ⊗ₜ[Γ(X, U)] n)

/-- The right-unit isomorphism multiplies a tensor section by its
structure-ring coordinate. -/
@[simp]
theorem schemeModuleTensorUnitIso_hom_section (M : X.Modules) (U : X.Opens)
    (m : Γ(M, U)) (r : Γ(X, U)) :
    (schemeModuleTensorUnitIso M).hom.app U
      (schemeModuleTensorSection M (SheafOfModules.unit X.ringCatSheaf) U m r) = r • m := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let W := schemeModuleTensorPresheaf M (SheafOfModules.unit X.ringCatSheaf)
  let e : W ≅ M.val := ρ_ (nativeModulePresheaf M)
  let g := (schemeModuleTensorUnitIso M).hom
  have hg : g = (A.homEquiv W M).symm e.hom := by
    rw [A.homEquiv_counit]
    rfl
  have h : A.unit.app W ≫ g.val = e.hom := calc
    _ = A.homEquiv W M g := (A.homEquiv_unit W M g).symm
    _ = e.hom := by rw [hg, Equiv.apply_symm_apply]
  change (A.unit.app W ≫ g.val).app (op U) (m ⊗ₜ[Γ(X, U)] r) = _
  rw [h]
  exact ModuleCat.MonoidalCategory.rightUnitor_hom_apply (R := Γ(X, U))
    (M := M.val.obj (op U)) m r

/-- Changing the right factor acts on the right coordinate of a tensor
section. -/
@[simp]
theorem schemeModuleTensorCongrRight_hom_section (M : X.Modules) {N P : X.Modules}
    (e : N ≅ P) (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)) :
    (schemeModuleTensorCongrRight M e).hom.app U (schemeModuleTensorSection M N U m n) =
      schemeModuleTensorSection M P U m (e.hom.app U n) := by
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit
  let W := schemeModuleTensorPresheaf M N
  let Z := schemeModuleTensorPresheaf M P
  let k : W ⟶ Z := (MonoidalCategory.whiskerLeftIso (nativeModulePresheaf M)
    ((Scheme.Modules.toPresheafOfModules X).mapIso e)).hom
  let z : W.obj (op U) := m ⊗ₜ[Γ(X, U)] n
  have h := congrArg (fun α : W ⟶ (F.obj Z).val ↦ α.app (op U) z) (η.naturality k)
  exact h.symm

end QtSelection.Geometry.Canonical
