import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPoint
import QtSelection.Geometry.FixedPointStalkIso

/-!
# Semilinear actions on the stalk of a quasi-coherent module
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- A cyclic section with the indicated annihilator gives a quotient frame
carrying the class of one to that section. -/
theorem exists_affineCyclicFrame_of_annihilator {B : Type u} [CommRing B] {M : Type u}
    [AddCommGroup M] [Module B M] (I : Ideal B) (z : M)
    (hSurj : ∀ t : M, ∃ r : B, r • z = t) (hKer : ∀ r : B, r • z = 0 ↔ r ∈ I) :
    ∃ frame : (B ⧸ I) ≃ₗ[B] M, frame 1 = z := by
  let f := LinearMap.toSpanSingleton B M z
  have hS : Function.Surjective f := hSurj
  have hI : I = LinearMap.ker f := Submodule.ext fun r ↦ (hKer r).symm
  let frame := (Submodule.quotEquivOfEq _ _ hI).trans (f.quotKerEquivOfSurjective hS)
  refine ⟨frame, ?_⟩
  change frame (Submodule.Quotient.mk (1 : B)) = z
  simp only [frame, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact LinearMap.toSpanSingleton_apply_one B M z

set_option hygiene false
local notation "R" => Γ(X, U)
local notation "S" => X.presheaf.stalk x
local notation "hx" => (Fact.out : x ∈ U)
local notation "N" => schemeModuleStalk M x
local notation "T" => (ModuleCat.restrictScalars β).obj (N)
set_option hygiene true

variable {X : Scheme.{u}} {U : X.Opens} (x : X) [Fact (x ∈ U)]

theorem fixedPointStalkIso_germ_appLE (f : X ≅ X) (hf : f.hom x = x)
    (hU : U ≤ f.hom ⁻¹ᵁ U) (r : R) :
    (fixedPointStalkIso f x hf).hom (X.presheaf.germ U x hx r) =
      X.presheaf.germ U x hx (f.hom.appLE U U hU r) := by
  let h : f.hom x ⤳ x := .of_eq hf
  simp only [fixedPointStalkIso_hom, TopCat.Presheaf.stalkCongr_hom, ConcreteCategory.comp_apply]
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx h,
    f.hom.germ_stalkMap_apply]
  exact (X.presheaf.germ_res_apply (homOfLE hU) x hx (f.hom.app U r)).symm

variable (M : X.Modules) [M.IsQuasicoherent]
  (α : Γ(X, U) →+* Γ(X, U)) (β : X.presheaf.stalk x →+* X.presheaf.stalk x)
  (h : ∀ r : Γ(X, U), X.presheaf.germ U x (Fact.out : x ∈ U) (α r) =
    β (X.presheaf.germ U x (Fact.out : x ∈ U) r))
  (g : Γ(M, U) →ₛₗ[α] Γ(M, U))

local instance affineOpenPointActionAlgebra : Algebra R S := schemeModuleOpenPointStalkAlgebra x hx
local instance affineOpenPointActionSourceModule : Module R N := Module.compHom N (algebraMap R S)
local instance affineOpenPointActionSourceTower : IsScalarTower R S N := IsScalarTower.of_compHom _ _ _
local instance affineOpenPointActionModule : Module R T := Module.compHom T (algebraMap R S)
local instance affineOpenPointActionTower : IsScalarTower R S T := IsScalarTower.of_compHom _ _ _

include h in
private def schemeModuleAffineOpenPointTwistedGerm : Γ(M, U) →ₗ[R] T where
  toFun z := schemeModuleOpenPointGerm x M (g z)
  map_add' z w := by
    change schemeModuleOpenPointGerm x M (g (z + w)) = _
    rw [map_add, map_add]
  map_smul' r z := by
    change schemeModuleOpenPointGerm x M (g (r • z)) =
      β (X.presheaf.germ U x hx r) • schemeModuleOpenPointGerm x M (g z)
    rw [map_smulₛₗ, _root_.map_smul]
    change X.presheaf.germ U x hx (α r) • schemeModuleOpenPointGerm x M (g z) = _
    rw [h r]

include h in
/-- The semilinear action on the actual stalk is the scalar extension of its
action on sections through the actual ring germ. -/
def schemeModuleAffineOpenPointSemilinear (hU : IsAffineOpen U) : N ⟶ T :=
  @ModuleCat.ofHom S _ N T (N).isAddCommGroup (N).isModule (T).isAddCommGroup (T).isModule
    ((schemeModuleAffineOpenPointGerm_isBaseChange x M hU).lift
    (schemeModuleAffineOpenPointTwistedGerm x M α β h g))

include h in
theorem schemeModuleAffineOpenPointSemilinear_germ (hU : IsAffineOpen U) (z : Γ(M, U)) :
    (schemeModuleAffineOpenPointSemilinear x M α β h g hU
      (schemeModuleStalkGerm M x U hx z) : N) = schemeModuleStalkGerm M x U hx (g z) :=
  (schemeModuleAffineOpenPointGerm_isBaseChange x M hU).lift_eq
    (schemeModuleAffineOpenPointTwistedGerm x M α β h g) z

/-- The ideal of an affine cyclic frame extends to the actual local ring,
and the localized frame uses the germ of the chart generator. -/
def schemeModuleAffineOpenPointQuotientFrame (hU : IsAffineOpen U) (I : Ideal R)
    (e : (R ⧸ I) ≃ₗ[R] Γ(M, U)) :
    (S ⧸ I.map (X.presheaf.germ U x hx).hom) ≃ₗ[S] N :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).toLinearEquiv.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) e).trans
      (schemeModuleAffineOpenPointStalkIso x M hU).toLinearEquiv)

theorem schemeModuleAffineOpenPointQuotientFrame_one (hU : IsAffineOpen U) (I : Ideal R)
    (e : (R ⧸ I) ≃ₗ[R] Γ(M, U)) :
    schemeModuleAffineOpenPointQuotientFrame x M hU I e 1 =
      schemeModuleStalkGerm M x U hx (e 1) := by
  unfold schemeModuleAffineOpenPointQuotientFrame
  change (schemeModuleAffineOpenPointStalkIso x M hU).hom
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) e (1 ⊗ₜ[R] 1)) = _
  rw [TensorProduct.AlgebraTensorModule.congr_tmul,
    schemeModuleAffineOpenPointStalkIso_hom_tmul, LinearEquiv.refl_apply, one_smul]

/-- The weight of an affine cyclic frame specializes to the weight of the
literal germ frame. -/
theorem schemeModuleAffineOpenPointQuotientFrame_weight (hU : IsAffineOpen U) (I : Ideal R)
    (e : (R ⧸ I) ≃ₗ[R] Γ(M, U)) (w : R) (hw : g (e 1) = w • e 1) :
    let i := schemeModuleAffineOpenPointQuotientFrame x M hU I e
    (schemeModuleAffineOpenPointSemilinear x M α β h g hU (i 1) : N) =
      X.presheaf.germ U x hx w • i 1 := by
  dsimp only
  rw [schemeModuleAffineOpenPointQuotientFrame_one,
    schemeModuleAffineOpenPointSemilinear_germ, hw, map_smulₛₗ]

end QtSelection.Geometry.Canonical
