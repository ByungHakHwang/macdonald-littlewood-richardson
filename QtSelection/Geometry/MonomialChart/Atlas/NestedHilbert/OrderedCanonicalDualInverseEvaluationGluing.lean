import QtSelection.Geometry.Canonical.ModuleIsoOnOpen
import QtSelection.Geometry.Canonical.SchemeModuleDualTensorInternalHom
import QtSelection.Geometry.Character.HaimanFerrersTwistedDualPullback
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualIntersectionGluing

/-!
# Gluing the old determinant comparison by its coinduced section evaluations
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "p" => orderedNestedFirstToNested K k
local notation "π" => nestedHilbertToBase K (k + 1) ((k + 1) + 1)
local notation "O" => (SheafOfModules.unit (Z).ringCatSheaf : (Z).Modules)
local notation "E" => (Scheme.Modules.pushforward p).obj (O)
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "M" => orderedNestedTwistedDualSheaf K k
local notation "F" => schemeModuleDualTensorInternalHomMap (E) (ω)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  (k : ℕ) [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The actual twisted dual realizes internal Hom into the canonical line
because the finite ordered direct image has finite projective affine sections. -/
def orderedNestedTwistedDualInternalHomIso :
    M ≅ schemeModuleInternalHom (E) (ω) := by
  let : (O).IsQuasicoherent := structureModule_isQuasicoherent (Z)
  let : (E).IsQuasicoherent := isQuasicoherent_affinePushforward (p) (O)
  let : IsLocallyNoetherian (N) := LocallyOfFiniteType.isLocallyNoetherian (π)
  let : Flat (p) := orderedNestedFirstToNested_flat_of_smaller_flat K k
  exact schemeModuleDualTensorInternalHomIso (E) (ω) (fun U ↦
    schemeModuleUnitPushforward_sections_finite_projective (p) U.1 U.2)

@[simp]
theorem orderedNestedTwistedDualInternalHomIso_hom :
    (orderedNestedTwistedDualInternalHomIso K k).hom = F := rfl

variable (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

local notation "U" => orderedCanonicalDualChartOpen K k

end QtSelection.Geometry.MonomialChart.Atlas
