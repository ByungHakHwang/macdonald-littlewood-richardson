import QtSelection.Geometry.Canonical.AffineDualProjectionFormula
import QtSelection.Geometry.Canonical.TildeAffinePullback
import QtSelection.Geometry.Canonical.TildeAffinePushforwardEvaluation
import QtSelection.Geometry.Canonical.TildeInternalHom
import QtSelection.Geometry.Canonical.TildeTensor

/-!
# The finite affine dual and its coefficient twist
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

/-- The tensor product of scheme modules preserves isomorphisms in both variables. -/
def schemeModuleTensorCongrIso {X : Scheme.{u}} {M M' N N' : X.Modules}
    (e : M ≅ M') (d : N ≅ N') :
    schemeModuleTensor M N ≅ schemeModuleTensor M' N' := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing X.presheaf :=
    SheafOfModules.forget X.ringCatSheaf
  let h : (F.obj M ⊗ F.obj N) ≅ (F.obj M' ⊗ F.obj N') := (F.mapIso e) ⊗ᵢ (F.mapIso d)
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso h

set_option hygiene false
local notation "U" => Spec (CommRingCat.of R)
local notation "f" => CommRingCat.ofHom (algebraMap R A)
local notation "p" => Spec.algebraMap R A
local notation "push" => Scheme.Modules.pushforward p
local notation "O" => SheafOfModules.unit (U).ringCatSheaf
local notation "D" => affineAlgebraDual R A
local notation "dualModule" => ModuleCat.of R (A →ₗ[R] R)
local notation "twistModule[" W "]" => ModuleCat.of R ((A →ₗ[R] R) ⊗[R] W)
local notation "coefficientModule[" H "]" => ModuleCat.of A (A ⊗[R] H)
local notation "coinductionModule[" W "]" => ModuleCat.of A ((A ⊗[R] W) ⊗[A] D)
set_option hygiene true

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- An algebra module with restricted scalars is its underlying module over the base ring. -/
def affineRestrictedModuleIso (V : Type u) [AddCommGroup V] [Module R V] [Module A V]
    [IsScalarTower R A V] :
    (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A V) ≅ ModuleCat.of R V :=
  (show (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A V) ≃ₗ[R] V from
    { toAddEquiv := AddEquiv.refl V
      map_smul' := fun r v ↦ IsScalarTower.algebraMap_smul A r (show V from v) }).toModuleIso

local notation "V" => Spec (CommRingCat.of A)
local notation "E" => (push).obj (SheafOfModules.unit (V).ringCatSheaf)

/-- The direct image of the affine algebra's structure module is the
associated module sheaf of its underlying base module. -/
def affinePushforwardUnitIsoTilde :
    E ≅ tilde (ModuleCat.of R A) :=
  (push).mapIso (tildeSelf (R := CommRingCat.of A)).symm ≪≫
    tildePushforwardAffineIso f (ModuleCat.of A A) ≪≫
    (tilde.functor (CommRingCat.of R)).mapIso (affineRestrictedModuleIso R A A)

/-- In the inverse affine direct-image identification, a module generator
is the corresponding regular function on the preimage open. -/
theorem affinePushforwardUnitIsoTilde_inv_toOpen (U₀ : (U).Opens) (a : A) :
    (affinePushforwardUnitIsoTilde R A).inv.val.app (op U₀)
      (tilde.toOpen (ModuleCat.of R A) U₀ a) =
    tilde.toOpen (ModuleCat.of A A) ((p) ⁻¹ᵁ U₀) a := by
  let N := ModuleCat.of A A
  let M := ModuleCat.of R A
  let C₀ := (ModuleCat.restrictScalars (f).hom).obj N
  let L := (affineRestrictedModuleIso R A A).inv
  let g := (tilde.functor (CommRingCat.of R)).map L
  let e := tildePushforwardAffineIso f N
  have h := congr($(tilde.toOpen_map_app L U₀) a)
  change g.val.app (op U₀) (tilde.toOpen M U₀ a) = tilde.toOpen C₀ U₀ a at h
  calc
    _ = e.inv.val.app (op U₀) (g.val.app (op U₀) (tilde.toOpen M U₀ a)) := rfl
    _ = e.inv.val.app (op U₀) (tilde.toOpen C₀ U₀ a) := congrArg _ h
    _ = _ := tildePushforwardAffineIso_inv_toOpen f N U₀ a

variable [Module.Finite R A] [Module.Projective R A]

/-- The internal dual of the direct image of the affine algebra's structure
module is the associated sheaf of its ordinary linear dual. -/
def affinePushforwardUnitDualIsoTilde :
    schemeModuleInternalHom E O ≅ tilde (ModuleCat.of R (A →ₗ[R] R)) := by
  let : Module.FinitePresentation R A := Module.finitePresentation_of_projective R A
  let e : schemeModuleInternalHom E O ≅ schemeModuleInternalHom (tilde (ModuleCat.of R A)) O :=
    (schemeModuleInternalHomFunctor O).mapIso (affinePushforwardUnitIsoTilde R A).symm.op
  let l := tildeInternalHomIso (R := CommRingCat.of R) (ModuleCat.of R A) (ModuleCat.of R R)
  exact e ≪≫ l

/-- The projection formula for the linear dual, as an isomorphism of modules over the base ring. -/
def affineDualTensorScalarIso (W : ModuleCat.{u} R) :
    twistModule[W] ≅ (ModuleCat.restrictScalars (algebraMap R A)).obj (coinductionModule[W]) :=
  ((TensorProduct.comm R (A →ₗ[R] R) W).trans (affineDualProjectionFormula R A W)).toModuleIso ≪≫
    (affineRestrictedModuleIso R A ((A ⊗[R] W) ⊗[A] D)).symm

/-- Tensoring the internal dual of the finite direct image with a
coefficient module agrees with pushing forward the twisted relative dual. -/
def affinePushforwardDualTensorIso (W : ModuleCat.{u} R) :
    schemeModuleTensor (schemeModuleInternalHom E O) (tilde W) ≅
      (push).obj (tilde (coinductionModule[W])) :=
  schemeModuleTensorCongrIso (affinePushforwardUnitDualIsoTilde R A) (Iso.refl _) ≪≫
    schemeModuleTensorTildeIso (R := CommRingCat.of R) (dualModule) W ≪≫
    (tilde.functor (CommRingCat.of R)).mapIso (affineDualTensorScalarIso R A W) ≪≫
    (tildePushforwardAffineIso f (coinductionModule[W])).symm

/-- The ordinary scalar extension module underlying the affine pullback. -/
def affineDeterminantPullbackTildeIso (H : ModuleCat.{u} R) :
    (Scheme.Modules.pullback p).obj (tilde H) ≅ tilde (ModuleCat.of A (A ⊗[R] H)) :=
  tildePullbackAffineIso f H ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso (extendScalarsAlongAlgebraMapIso R A H)

/-- An algebra-linear determinant identification on the affine cover
identifies the twisted internal dual with the direct image of the
pulled-back determinant module. -/
def affinePushforwardDualTensorIsoOfDeterminant (W H : ModuleCat.{u} R)
    (e : (A ⊗[R] H) ≃ₗ[A] (A ⊗[R] W) ⊗[A] D) :
    schemeModuleTensor (schemeModuleInternalHom E O) (tilde W) ≅
      (push).obj ((Scheme.Modules.pullback p).obj (tilde H)) := by
  let eM : ModuleCat.of A ((A ⊗[R] W) ⊗[A] D) ≅ ModuleCat.of A (A ⊗[R] H) := e.symm.toModuleIso
  exact affinePushforwardDualTensorIso R A W ≪≫
    (push).mapIso ((tilde.functor (CommRingCat.of A)).mapIso eM ≪≫
      (affineDeterminantPullbackTildeIso R A H).symm)

/-- The determinant isomorphism after expressing the twisted dual as an
associated module sheaf. -/
def affineDeterminantAssociatedIso (W H : ModuleCat.{u} R)
    (e : (A ⊗[R] H) ≃ₗ[A] (A ⊗[R] W) ⊗[A] D) :
    tilde (twistModule[W]) ≅ (push).obj ((Scheme.Modules.pullback p).obj (tilde H)) :=
  (tilde.functor (CommRingCat.of R)).mapIso (affineDualTensorScalarIso R A W) ≪≫
    (tildePushforwardAffineIso f (coinductionModule[W])).symm ≪≫
    (push).mapIso ((tilde.functor (CommRingCat.of A)).mapIso e.symm.toModuleIso ≪≫
      (affineDeterminantPullbackTildeIso R A H).symm)

/-- The inverse of the old affine determinant comparison factors through
the associated ordinary module of the twisted dual. -/
theorem affinePushforwardDualTensorIsoOfDeterminant_inv_assoc (W H : ModuleCat.{u} R)
    (e : (A ⊗[R] H) ≃ₗ[A] (A ⊗[R] W) ⊗[A] D) :
    (affinePushforwardDualTensorIsoOfDeterminant R A W H e).inv =
      (affineDeterminantAssociatedIso R A W H e).inv ≫
        (schemeModuleTensorTildeIso (R := CommRingCat.of R) (dualModule) W).inv ≫
        (schemeModuleTensorCongrIso («X» := U) (affinePushforwardUnitDualIsoTilde R A)
          (Iso.refl (tilde (R := CommRingCat.of R) W))).inv := by
  unfold affinePushforwardDualTensorIsoOfDeterminant affinePushforwardDualTensorIso
    affineDeterminantAssociatedIso
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc]

omit [Module.Finite R A] [Module.Projective R A] in
/-- The affine determinant comparison applies the native determinant
equivalence to each generator of the ordinary tensor product. -/
theorem affineDeterminantAssociatedIso_hom_apply_native (W H : ModuleCat.{u} R)
    (e : (A ⊗[R] H) ≃ₗ[A] (A ⊗[R] W) ⊗[A] D)
    (U₀ : (U).Opens) (z : twistModule[W]) :
    (affineDeterminantAssociatedIso R A W H e).hom.val.app (op U₀)
      (tilde.toOpen (twistModule[W]) U₀ z) =
    (affineDeterminantPullbackTildeIso R A H).inv.val.app (op (p ⁻¹ᵁ U₀))
      (tilde.toOpen (coefficientModule[H]) (p ⁻¹ᵁ U₀)
        (e.symm (affineDualProjectionFormula R A W (TensorProduct.comm R (A →ₗ[R] R) W z)))) := by
  let l := affineDualTensorScalarIso R A W
  let k := affineDeterminantPullbackTildeIso R A H
  let m : coinductionModule[W] ⟶ coefficientModule[H] := e.symm.toModuleIso.hom
  let a := (tilde.functor (CommRingCat.of R)).map l.hom
  let b := (tildePushforwardAffineIso f (coinductionModule[W])).inv
  let c := ((push).map ((tilde.functor (CommRingCat.of A)).map m))
  let Y₀ := p ⁻¹ᵁ U₀
  let u := (TensorProduct.comm R (A →ₗ[R] R) W).trans (affineDualProjectionFormula R A W)
  let z₀ := tilde.toOpen (twistModule[W]) U₀ z
  let z₁ := a.val.app (op U₀) z₀
  let z₂ := tilde.toOpen (coinductionModule[W]) Y₀ (u z)
  let z₃ := tilde.toOpen (coefficientModule[H]) Y₀ (e.symm (u z))
  have h₁ : z₁ = tilde.toOpen _ U₀ (l.hom z) := congr($(tilde.toOpen_map_app l.hom U₀) z)
  have h₂ : b.val.app (op U₀) z₁ = z₂ := by
    rw [h₁]
    exact tildePushforwardAffineIso_inv_toOpen f (coinductionModule[W]) U₀ (l.hom z)
  have h₃ : c.val.app (op U₀) z₂ = z₃ := congr($(tilde.toOpen_map_app m Y₀) (u z))
  change k.inv.val.app (op Y₀) (c.val.app (op U₀) (b.val.app (op U₀) z₁)) = _
  exact congrArg (k.inv.val.app (op Y₀)) ((congrArg (c.val.app (op U₀)) h₂).trans h₃)

end QtSelection.Geometry.Canonical
