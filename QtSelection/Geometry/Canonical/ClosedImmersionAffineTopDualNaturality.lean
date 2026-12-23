import QtSelection.Geometry.Canonical.ClosedImmersionAffineTopDualData
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenExtNaturality
import QtSelection.Geometry.Canonical.AffineTopExtCotangentNaturality

/-!
# Precomposition in the affine closed-immersion top dual comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex HomologicalComplex
open Opposite KaehlerDifferential

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4200

set_option hygiene false
local notation "V" => i ⁻¹ᵁ U
local notation "Rsec" => Γ(Y, U)
local notation "Bsec" => Γ(X, i ⁻¹ᵁ U)
local notation "W" => relativeExteriorCotangentSheaf κ f (k + 1 + s)
local notation "Q" => relativeExteriorCotangentSheaf κ (i ≫ f) s
local notation "Push" => Scheme.Modules.pushforward i
local notation "G" => schemeModuleSectionsOnOpen U
local notation "G₁" => Functor.mapHomologicalComplex (G) (ComplexShape.up ℤ)
local notation "aKR" => ((affineBaseSections κ f).app (op U)).hom.toAlgebra
local notation "aKB" => ((affineBaseSections κ (i ≫ f)).app (op V)).hom.toAlgebra
local notation "qTop" => (k + 1)
set_option hygiene true

variable {κ : Type u} [CommRing κ] {X Y : Scheme.{u}} {i : X ⟶ Y} [IsClosedImmersion i]
  {f : Y ⟶ Spec (CommRingCat.of κ)} {M : X.Modules} [M.IsQuasicoherent]
  {U : Y.Opens} {k s : ℕ} (a : ClosedImmersionAffineTopDualData κ i f M U k s)

local instance topDualNaturalityQuotientAlgebra : Algebra Rsec Bsec := (i.app U).hom.toAlgebra

/-- The native affine top dual map intertwines actual chain lifts with
precomposition on the determinant-valued internal Hom. -/
theorem ClosedImmersionAffineTopDualData.sectionsEquiv_precomp
    (K : CochainComplex Y.Modules ℤ) (d : ℤ) (e : K.homology 0 ≅ (Push).obj M)
    [CochainComplex.IsStrictlyLE ((G₁).obj K) d]
    [CochainComplex.IsGE ((G₁).obj K) 0] [CochainComplex.IsLE ((G₁).obj K) 0]
    [∀ j : ℤ, Projective (((G₁).obj K).X j)]
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent)
    (hD : ∀ j : ℤ, ((schemeModuleReflectedInternalHom K (W)).X j).IsQuasicoherent)
    (g : K ⟶ K) (φ : M ⟶ M) (hg : homologyMap g 0 ≫ e.hom = e.hom ≫ (Push).map φ)
    (z : Γ((schemeModuleReflectedInternalHom K (W)).homology (qTop : ℕ), U)) :
    a.sectionsEquiv K d e hK hD ((homologyMap (schemeModuleReflectedInternalHomMap g (W)) (qTop : ℕ)).app U z) =
      ((Push).map (schemeModuleInternalHomPrecomp (N := Q) φ)).app U (a.sectionsEquiv K d e hK hD z) := by
  let _ : Algebra κ Rsec := aKR
  let _ : Algebra κ Bsec := aKB
  let _ : Fintype a.index := a.indexFintype
  let E₀ := Γ(M, V)
  let _ : Module Rsec E₀ := Module.compHom _ (i.app U).hom
  let _ : IsScalarTower Rsec Bsec E₀ := IsScalarTower.of_compHom _ _ _
  let g₀ : E₀ →ₗ[Bsec] E₀ := (φ.val.app (op V)).hom
  let P := (Push).obj M
  let eR := schemeModuleAffineOpenExtEquiv a.affine K P (W) d e hK hD a.frame qTop
  let Dg := homologyMap (schemeModuleReflectedInternalHomMap g (W)) (qTop : ℕ)
  let ξ := eR.symm z
  let ψ := extFiniteFreeRegularCotangentEquiv a.equations a.equations_generate (i.app_surjective U a.affine)
    a.equations_regular a.moduleBasis a.quotientFrame a.cotangentBasis a.split
  let T := closedImmersionAffineTopDualTargetSectionsEquiv κ i f a.affine M s
  let Hφ := (Push).map (schemeModuleInternalHomPrecomp (N := Q) φ)
  let t := T.symm (ψ ξ)
  have hξ : eR.symm (Dg.app U z) =
      (Ext.mk₀ (ModuleCat.ofHom (g₀.restrictScalars Rsec))).comp ξ (zero_add qTop) := by
    apply eR.injective
    rw [eR.apply_symm_apply]
    have h := schemeModuleAffineOpenExtEquiv_precomp a.affine K P (W) d e hK hD a.frame g
      ((Push).map φ) hg qTop ξ
    change eR ((Ext.mk₀ (ModuleCat.ofHom (g₀.restrictScalars Rsec))).comp ξ (zero_add qTop)) =
      Dg.app U (eR ξ) at h
    exact (h.trans (congrArg (Dg.app U) (eR.apply_symm_apply z))).symm
  change T.symm (ψ (eR.symm (Dg.app U z))) = Hφ.app U t
  apply T.injective
  rw [T.apply_symm_apply, hξ]
  have hψ := extFiniteFreeRegularCotangentEquiv_precomp a.equations a.equations_generate
    (i.app_surjective U a.affine) a.equations_regular a.moduleBasis a.quotientFrame a.cotangentBasis a.split g₀ ξ
  let dQ := (relativeExteriorCotangentSectionsEquiv κ (i ≫ f) s (a.affine.preimage i)).symm
  have hT : ((show E₀ →ₗ[Bsec] ⋀[Bsec]^s Ω[Bsec⁄κ] from T t).comp g₀) = T (Hφ.app U t) := by
    apply LinearMap.ext
    intro z
    change dQ (schemeModuleInternalHomSectionEval M (Q) V t (g₀ z)) =
      dQ (schemeModuleInternalHomSectionEval M (Q) V ((schemeModuleInternalHomPrecomp φ).app V t) z)
    exact congrArg dQ (LinearMap.congr_fun (schemeModuleInternalHomSectionEval_precomp (N := Q) φ V t) z).symm
  exact hψ.trans ((congrArg (fun v : E₀ →ₗ[Bsec] ⋀[Bsec]^s Ω[Bsec⁄κ] ↦ v.comp g₀)
    (T.apply_symm_apply (ψ ξ))).symm.trans hT)

end QtSelection.Geometry.Canonical
