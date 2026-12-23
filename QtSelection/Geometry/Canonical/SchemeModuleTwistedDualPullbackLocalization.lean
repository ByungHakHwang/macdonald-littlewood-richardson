import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPullbackUnit
import QtSelection.Geometry.Canonical.SchemeModuleInternalDualPullbackOfBasis
import QtSelection.Geometry.Canonical.SchemeModulePullbackQuasicoherent
import QtSelection.Geometry.Canonical.LocalizationAffineOpenSections

/-!
# Gluing the tensor and dual pullback comparisons under coefficient localization
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u v

variable {A : Type u} [CommRing A] {X : Scheme.{u}}
  (π : X ⟶ Spec (CommRingCat.of A)) (T : Submonoid A)

local notation "g" => Spec.algebraMap A (Localization T)
local notation "Y" => pullback (g) π
local notation "f" => pullback.snd (g) π
local notation "L" => Scheme.Modules.pullback (f)
local notation "O[" Z "]" => SheafOfModules.unit (Z).ringCatSheaf

private theorem coefficientLocalizationPreimage_isBasis {ι : Type v} (B : ι → X.Opens)
    (hB : Opens.IsBasis (Set.range B)) : Opens.IsBasis (Set.range (fun i ↦ (f) ⁻¹ᵁ B i)) := by
  convert hB.of_isInducing (pullbackLocalization_isInducing π T) using 1
  ext U
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨B i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨V, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

private theorem coefficientLocalizationProjection_isAffineHom : IsAffineHom (f) :=
  MorphismProperty.pullback_snd (g) π (isAffineHom_of_isAffine (g))

private theorem preimage_isOpenCover_of_isBasis {ι : Type v} (B : ι → X.Opens)
    (hB : Opens.IsBasis (Set.range B)) : IsOpenCover (fun i ↦ (f) ⁻¹ᵁ B i) := by
  let V (a : ι) := (f) ⁻¹ᵁ B a
  obtain ⟨S, hS, he⟩ := Opens.isBasis_iff_cover.mp
    (coefficientLocalizationPreimage_isBasis π T B hB) ⊤
  change iSup V = ⊤
  apply le_antisymm le_top
  rw [he]
  apply sSup_le
  intro U hU
  obtain ⟨a, rfl⟩ := hS hU
  exact le_iSup V a

set_option hygiene false
local notation "D" => schemeModuleInternalHom M (O[X])
local notation "D'" => schemeModuleInternalHom ((L).obj M) (O[Y])
set_option hygiene true

variable (M W : X.Modules) [M.IsQuasicoherent] [W.IsQuasicoherent]

/-- Pullback along a coefficient localization commutes with the actual
tensor of quasicoherent scheme modules. -/
def schemeModuleTensorPullbackLocalizationIso :
    (L).obj (schemeModuleTensor M W) ≅ schemeModuleTensor ((L).obj M) ((L).obj W) := by
  let _ : IsAffineHom (f) := coefficientLocalizationProjection_isAffineHom π T
  let B : {U : X.Opens // IsAffineOpen U} → X.Opens := Subtype.val
  have hBX : Opens.IsBasis (Set.range B) := by
    rw [show Set.range B = X.affineOpens from Subtype.range_coe]
    exact X.isBasis_affineOpens
  have hBY := coefficientLocalizationPreimage_isBasis π T B hBX
  let _ : IsIso (schemeModuleTensorPullbackMap (f) M W) :=
    schemeModuleTensorPullbackMap_isIso_of_basis (f) M W B hBX hBY
      (fun a ↦ schemeModulePullbackSectionIsBaseChange_of_affineOpen (f) a.2 (a.2.preimage (f)) M)
      (fun a ↦ schemeModulePullbackSectionIsBaseChange_of_affineOpen (f) a.2 (a.2.preimage (f)) W)
  exact asIso (schemeModuleTensorPullbackMap (f) M W)

/-- The actual pullback of a twisted internal dual identifies with the
twisted dual of the actual pullbacks. The local finite projective modules and
the pullback unit determine the comparison on the whole localized scheme. -/
def schemeModuleTwistedDualPullbackLocalizationIso {ι : Type v} (B : ι → X.Opens)
    (hBX : Opens.IsBasis (Set.range B)) (hU : ∀ a, IsAffineOpen (B a))
    (hproj : ∀ a, Module.Finite Γ(X, B a) Γ(M, B a) ∧ Module.Projective Γ(X, B a) Γ(M, B a)) :
    (L).obj (schemeModuleTensor (D) W) ≅ schemeModuleTensor (D') ((L).obj W) := by
  let _ : IsAffineHom (f) := coefficientLocalizationProjection_isAffineHom π T
  let hV (a : ι) := (hU a).preimage (f)
  have hBY := coefficientLocalizationPreimage_isBasis π T B hBX
  let _ : ((L).obj M).IsQuasicoherent :=
    schemeModulePullback_isQuasicoherent_of_affineCover (f) M B
      (preimage_isOpenCover_of_isBasis π T B hBX) hU hV
  have hM (a : ι) : schemeModulePullbackSectionIsBaseChange (f) M (B a) :=
    schemeModulePullbackSectionIsBaseChange_of_affineOpen (f) (hU a) (hV a) M
  have hW (a : ι) : schemeModulePullbackSectionIsBaseChange (f) W (B a) :=
    schemeModulePullbackSectionIsBaseChange_of_affineOpen (f) (hU a) (hV a) W
  have hD (a : ι) : schemeModulePullbackSectionIsBaseChange (f) (D) (B a) := by
    let _ : Module.Finite Γ(X, B a) Γ(M, B a) := (hproj a).1
    let _ : Module.Projective Γ(X, B a) Γ(M, B a) := (hproj a).2
    let _ : ((D).restrict (hU a).fromSpec).IsQuasicoherent :=
      schemeModuleInternalDual_restrictFromSpec_isQuasicoherent M (hU a)
    exact schemeModulePullbackSectionIsBaseChange_of_affineOpen (f) (hU a) (hV a) (D)
  let _ : IsIso (schemeModuleTensorPullbackMap (f) (D) M) :=
    schemeModuleTensorPullbackMap_isIso_of_basis (f) (D) M B hBX hBY hD hM
  let _ : IsIso (schemeModuleTensorPullbackMap (f) (D) W) :=
    schemeModuleTensorPullbackMap_isIso_of_basis (f) (D) W B hBX hBY hD hW
  let _ : IsIso (schemeModuleInternalDualPullbackMap (f) M) :=
    schemeModuleInternalDualPullbackMap_isIso_of_basis (f) M B hBX hBY hU hV hproj hM
  exact asIso (schemeModuleTensorPullbackMap (f) (D) W) ≪≫
    schemeModuleTensorCongrIso (asIso (schemeModuleInternalDualPullbackMap (f) M)) (Iso.refl _)

end QtSelection.Geometry.Canonical
