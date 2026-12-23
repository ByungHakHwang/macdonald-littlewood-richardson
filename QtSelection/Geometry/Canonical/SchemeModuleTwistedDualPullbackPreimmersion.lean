import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPullbackUnit
import QtSelection.Geometry.Canonical.SchemeModuleInternalDualPullbackOfBasis
import QtSelection.Geometry.Canonical.SchemeModulePullbackQuasicoherent

/-!
# Pullback of a twisted dual along an affine preimmersion
-/

noncomputable section

set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

local notation "O[" Z "]" => SheafOfModules.unit (Z).ringCatSheaf

set_option hygiene false
local notation "L" => Scheme.Modules.pullback f
local notation "D" => schemeModuleInternalHom M (O[X])
local notation "D'" => schemeModuleInternalHom ((L).obj M) (O[Y])
set_option hygiene true

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f] [IsPreimmersion f]
  (M W : X.Modules) [M.IsQuasicoherent] [W.IsQuasicoherent]

/-- Scalar extension on affine sections and the isomorphism properties of
the native comparison maps for a twisted dual. -/
structure SchemeModuleTwistedDualPullbackComparison : Prop where
  pullbackQuasicoherent : ((L).obj M).IsQuasicoherent
  sectionsBaseChange : ∀ U : X.affineOpens, schemeModulePullbackSectionIsBaseChange f M U.1
  tensorEvaluation : IsIso (schemeModuleTensorPullbackMap f (D) M)
  tensorTwist : IsIso (schemeModuleTensorPullbackMap f (D) W)
  dual : let _ := tensorEvaluation; IsIso (schemeModuleInternalDualPullbackMap f M)

/-- The native comparison maps are isomorphisms for a finite projective
module and a quasicoherent twist along an affine preimmersion. -/
theorem schemeModuleTwistedDualPullbackPreimmersionComparison
    (hproj : ∀ U : X.affineOpens,
      Module.Finite Γ(X, U.1) Γ(M, U.1) ∧ Module.Projective Γ(X, U.1) Γ(M, U.1)) :
    SchemeModuleTwistedDualPullbackComparison f M W := by
  let B : X.affineOpens → X.Opens := Subtype.val
  let hU (a : X.affineOpens) : IsAffineOpen (B a) := a.2
  let hV (a : X.affineOpens) := (hU a).preimage f
  have hBX : Opens.IsBasis (Set.range B) := by
    rw [show Set.range B = X.affineOpens from Subtype.range_coe]
    exact X.isBasis_affineOpens
  have hBY : Opens.IsBasis (Set.range (fun i ↦ f ⁻¹ᵁ B i)) := by
    convert hBX.of_isInducing f.isEmbedding.isInducing using 1
    ext V
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨B a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨U, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  have hCover : IsOpenCover (fun i ↦ f ⁻¹ᵁ B i) := by
    let V (a : X.affineOpens) := f ⁻¹ᵁ B a
    obtain ⟨S, hS, he⟩ := Opens.isBasis_iff_cover.mp hBY ⊤
    change iSup V = ⊤
    apply le_antisymm le_top
    rw [he]
    exact sSup_le (fun U hU ↦ by
      obtain ⟨a, rfl⟩ := hS hU
      exact le_iSup V a)
  let hPull : ((L).obj M).IsQuasicoherent :=
    schemeModulePullback_isQuasicoherent_of_affineCover f M B hCover hU hV
  let _ : ((L).obj M).IsQuasicoherent := hPull
  have hM (a : X.affineOpens) : schemeModulePullbackSectionIsBaseChange f M (B a) :=
    schemeModulePullbackSectionIsBaseChange_of_affineOpen f (hU a) (hV a) M
  have hW (a : X.affineOpens) : schemeModulePullbackSectionIsBaseChange f W (B a) :=
    schemeModulePullbackSectionIsBaseChange_of_affineOpen f (hU a) (hV a) W
  have hD (a : X.affineOpens) : schemeModulePullbackSectionIsBaseChange f (D) (B a) := by
    let _ : Module.Finite Γ(X, B a) Γ(M, B a) := (hproj a).1
    let _ : Module.Projective Γ(X, B a) Γ(M, B a) := (hproj a).2
    let _ : ((D).restrict (hU a).fromSpec).IsQuasicoherent :=
      schemeModuleInternalDual_restrictFromSpec_isQuasicoherent M (hU a)
    exact schemeModulePullbackSectionIsBaseChange_of_affineOpen f (hU a) (hV a) (D)
  let hEval : IsIso (schemeModuleTensorPullbackMap f (D) M) :=
    schemeModuleTensorPullbackMap_isIso_of_basis f (D) M B hBX hBY hD hM
  let _ : IsIso (schemeModuleTensorPullbackMap f (D) M) := hEval
  let hTwist : IsIso (schemeModuleTensorPullbackMap f (D) W) :=
    schemeModuleTensorPullbackMap_isIso_of_basis f (D) W B hBX hBY hD hW
  exact ⟨hPull, hM, hEval, hTwist,
    schemeModuleInternalDualPullbackMap_isIso_of_basis f M B hBX hBY hU hV hproj hM⟩

/-- The canonical pullback of a twisted dual is the twisted dual of the
pullbacks along an affine preimmersion, when the original module has
finite projective sections on its affine opens. -/
def schemeModuleTwistedDualPullbackPreimmersionIso
    (hproj : ∀ U : X.affineOpens,
      Module.Finite Γ(X, U.1) Γ(M, U.1) ∧ Module.Projective Γ(X, U.1) Γ(M, U.1)) :
    (L).obj (schemeModuleTensor (D) W) ≅ schemeModuleTensor (D') ((L).obj W) := by
  let h := schemeModuleTwistedDualPullbackPreimmersionComparison f M W hproj
  let _ : IsIso (schemeModuleTensorPullbackMap f (D) M) := h.tensorEvaluation
  let _ : IsIso (schemeModuleTensorPullbackMap f (D) W) := h.tensorTwist
  let _ : IsIso (schemeModuleInternalDualPullbackMap f M) := h.dual
  exact asIso (schemeModuleTensorPullbackMap f (D) W) ≪≫
    schemeModuleTensorCongrIso (asIso (schemeModuleInternalDualPullbackMap f M)) (Iso.refl _)

end QtSelection.Geometry.Canonical
