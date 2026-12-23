import QtSelection.Geometry.Canonical.AffineCoherentPushforward
import QtSelection.Geometry.Canonical.ClosedImmersionModuleStalk
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPoint

/-!
# Affine coefficient comparison for closed direct image stalks
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "V" => i ⁻¹ᵁ U
local notation "R" => Γ(Y, U)
local notation "S" => Y.presheaf.stalk (i y)
local notation "A" => (ModuleCat.restrictScalars (i.app U).hom).obj
  ((schemeModuleSectionsOnOpen (V)).obj M)
local notation "P" => (Scheme.Modules.pushforward i).obj M
local notation "T" => (ModuleCat.restrictScalars (i.stalkMap y).hom).obj (schemeModuleStalk M y)
set_option hygiene true

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  {U : Y.Opens} (y : X) [Fact (i y ∈ U)] (M : X.Modules) [M.IsQuasicoherent]

local instance closedImmersionAffineOpenStalkAlgebra : Algebra R S :=
  schemeModuleOpenPointStalkAlgebra (i y) Fact.out

local instance closedImmersionAffineOpenSourcePoint : Fact (y ∈ V) :=
  ⟨(Fact.out : i y ∈ U)⟩

/-- Localizing the native affine section module of a closed direct image
gives the literal source stalk with scalars restricted from the ambient stalk. -/
def closedImmersionAffineOpenStalkIso (hU : IsAffineOpen U) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (A) ≅ T := by
  let _ : (P).IsQuasicoherent := isQuasicoherent_affinePushforward i M
  exact schemeModuleAffineOpenPointStalkIso (i y) (P) hU ≪≫
    closedImmersionModulePushforwardStalkIso i M y

/-- A pure tensor maps to the scalar multiple of the literal source germ. -/
theorem closedImmersionAffineOpenStalkIso_hom_tmul (hU : IsAffineOpen U)
    (r : S) (m : A) :
    (closedImmersionAffineOpenStalkIso i y M hU).hom (r ⊗ₜ[R] m) =
      r • (show T from schemeModuleOpenPointGerm (U := V) y M m) := by
  let _ : (P).IsQuasicoherent := isQuasicoherent_affinePushforward i M
  let e := schemeModuleAffineOpenPointStalkIso (i y) (P) hU
  let q := closedImmersionModulePushforwardStalkIso i M y
  change q.hom (e.hom (r ⊗ₜ[R] m)) = _
  change q.hom ((schemeModuleAffineOpenPointStalkIso (i y) (P) hU).hom (r ⊗ₜ[R] m)) = _
  rw [schemeModuleAffineOpenPointStalkIso_hom_tmul, map_smul]
  exact congrArg (r • ·) (schemeModulePushforwardStalkMap_germ i M y U Fact.out m)

/-- The basis numerator has precisely its original germ in the source stalk. -/
theorem closedImmersionAffineOpenStalkIso_hom_one_tmul (hU : IsAffineOpen U)
    (m : A) :
    (closedImmersionAffineOpenStalkIso i y M hU).hom ((1 : S) ⊗ₜ[R] m) =
      (show T from schemeModuleOpenPointGerm (U := V) y M m) :=
  (closedImmersionAffineOpenStalkIso_hom_tmul i y M hU 1 m).trans (one_smul _ _)

end QtSelection.Geometry.Canonical
