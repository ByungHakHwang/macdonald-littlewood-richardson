import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPointExt

/-!
# The pure-germ description of affine-to-stalk Ext
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite
open HomologicalComplex CochainComplex QtSelection.Geometry.Cohomology
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : X) [hxU : Fact (x ∈ U)]

local notation "hx" => (Fact.out : x ∈ U)
local notation "SecRing" => Γ(X, U)
local notation "StalkRing" => X.presheaf.stalk x
local instance openPointExtGeneratorAlgebra : Algebra SecRing StalkRing := schemeModuleOpenPointStalkAlgebra x hx
local notation "E" => ModuleCat.extendScalars (algebraMap SecRing StalkRing)
local notation "G" => schemeModuleSectionsOnOpen U
local notation "F" => schemeModuleStalkFunctor X x
local notation "c" => ComplexShape.up ℤ
local notation "G₁" => Functor.mapHomologicalComplex (G) c
local notation "F₁" => Functor.mapHomologicalComplex (F) c

/-- The inverse native Ext comparison sends the germ of an affine cohomology
section to flat base change of the same affine Ext class. -/
theorem schemeModuleAffineOpenExtEquiv_point_germ
    (K : CochainComplex X.Modules ℤ) (A N : X.Modules) [A.IsQuasicoherent] [N.IsQuasicoherent]
    (d : ℤ) (e : K.homology 0 ≅ A)
    [CochainComplex.IsStrictlyLE ((G₁).obj K) d]
    [CochainComplex.IsGE ((G₁).obj K) 0] [CochainComplex.IsLE ((G₁).obj K) 0]
    [CochainComplex.IsStrictlyLE ((F₁).obj K) d]
    [CochainComplex.IsGE ((F₁).obj K) 0] [CochainComplex.IsLE ((F₁).obj K) 0]
    [∀ i : ℤ, Module.Finite SecRing (((G₁).obj K).X i)]
    [∀ i : ℤ, Module.Projective SecRing (((G₁).obj K).X i)]
    [∀ i : ℤ, Projective (((G₁).obj K).X i)] [∀ i : ℤ, Projective (schemeModuleStalk (K.X i) x)]
    (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent)
    (hL : ∀ i : ℤ, ((schemeModuleReflectedInternalHom K N).X i).IsQuasicoherent)
    (v : Γ(N, U) ≃ₗ[SecRing] SecRing)
    (hEval : ∀ i : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x)) (n : ℕ)
    (B : ModuleCat.{u} StalkRing) (eA : schemeModuleStalk A x ≅ B)
    (z : Γ((schemeModuleReflectedInternalHom K N).homology n, U)) :
    let _ : Module.Flat SecRing StalkRing := schemeModuleAffineOpenPointFlat hU x
    let J := (linearExtFunctor StalkRing (ModuleCat.{u} StalkRing) n).flip.obj (ModuleCat.of StalkRing StalkRing)
    (J.map eA.inv.op) ((schemeModuleNativeStalkExtFromResolutionEquiv (X := X) x K A N d e
        (schemeModuleAffineOpenPointFrame x N hU v) hEval n).symm
          (schemeModuleStalkGerm ((schemeModuleReflectedInternalHom K N).homology n) x U hx z)) =
      (extDualFlatBaseChangeIso SecRing StalkRing ((G₁).obj K) d ((G).obj A) n
        (schemeModuleAffineOpenResolutionIso hU K A hK e) ≪≫
        J.mapIso ((schemeModuleAffineOpenPointStalkIso x A hU) ≪≫ eA).symm.op).hom
        ((1 : StalkRing) ⊗ₜ[SecRing, algebraMap SecRing StalkRing]
          (schemeModuleAffineOpenExtEquiv hU K A N d e hK hL v n).symm z) := by
  let _ : Module.Flat SecRing StalkRing := schemeModuleAffineOpenPointFlat hU x
  let H := (schemeModuleReflectedInternalHom K N).homology n
  let _ : H.IsQuasicoherent := schemeComplexHomology_isQuasicoherent _ _ hL
  let θ := schemeModuleAffineOpenPointStalkIso x H hU
  let θA := schemeModuleAffineOpenPointStalkIso x A hU
  let eR := schemeModuleAffineOpenExtEquiv hU K A N d e hK hL v n
  let eS := schemeModuleNativeStalkExtFromResolutionEquiv (X := X) x K A N d e
    (schemeModuleAffineOpenPointFrame x N hU v) hEval n
  let b := extDualFlatBaseChangeIso SecRing StalkRing ((G₁).obj K) d ((G).obj A) n
    (schemeModuleAffineOpenResolutionIso hU K A hK e)
  let J := (linearExtFunctor StalkRing (ModuleCat.{u} StalkRing) n).flip.obj (ModuleCat.of StalkRing StalkRing)
  let ξ := eR.symm z
  let t := (1 : StalkRing) ⊗ₜ[SecRing, algebraMap SecRing StalkRing] ξ
  have h : (E).map eR.toModuleIso.hom ≫ θ.hom = b.hom ≫ J.map θA.inv.op ≫ eS.toModuleIso.hom :=
    schemeModuleAffineOpenExtEquiv_point hU x K A N d e hK hL v hEval n
  have ht := congrArg (fun (f : (E).obj (ModuleCat.of SecRing (Ext ((G).obj A) (ModuleCat.of SecRing SecRing) n)) ⟶
    schemeModuleStalk H x) ↦ f t) h
  have hξ : ((E).map eR.toModuleIso.hom) t =
      ((1 : StalkRing) ⊗ₜ[SecRing, algebraMap SecRing StalkRing] eR ξ) := rfl
  have ht' : θ.hom ((1 : StalkRing) ⊗ₜ[SecRing, algebraMap SecRing StalkRing] eR ξ) =
      eS (J.map θA.inv.op (b.hom t)) :=
    (congrArg θ.hom hξ).symm.trans ht
  have hr : θ.hom ((1 : StalkRing) ⊗ₜ[SecRing, algebraMap SecRing StalkRing] eR ξ) =
      schemeModuleStalkGerm H x U hx z := by
    rw [show eR ξ = z from eR.apply_symm_apply z]
    exact (schemeModuleAffineOpenPointStalkIso_hom_tmul x H hU 1 z).trans (one_smul _ _)
  have hS : eS.symm (schemeModuleStalkGerm H x U hx z) = J.map θA.inv.op (b.hom t) :=
    (congrArg eS.symm (hr.symm.trans ht')).trans (eS.symm_apply_apply _)
  change J.map eA.inv.op (eS.symm (schemeModuleStalkGerm H x U hx z)) =
    (b.hom ≫ J.map (θA ≪≫ eA).inv.op) t
  rw [hS]
  have ha : J.map (θA ≪≫ eA).inv.op = J.map θA.inv.op ≫ J.map eA.inv.op :=
    J.map_comp θA.inv.op eA.inv.op
  exact (congrArg (fun k ↦ k t) (congrArg (b.hom ≫ ·) ha)).symm

end QtSelection.Geometry.Canonical
