import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomQuasicoherent
import QtSelection.Geometry.Character.HaimanFerrersProjective
import QtSelection.Geometry.Character.HaimanFerrersTwistedDualPullbackAction
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedLocalizedTwistedDualMap

/-!
# Extending ordered scalar equivariance on the localized Haiman incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjSpace

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false

variable (K : Type u) [Field K] {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (J : Submonoid (CoordinateRing K (ferrersWords E)))

local notation "A" => CoordinateRing K (ferrersWords E)
local notation "T" => Localization J
local notation "b" => Spec.algebraMap A (T) ≫ ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
local notation "Z" => orderedNestedFirstScheme K k
local notation "N'" => haimanFerrersOrdinary K E (T)
local notation "Y'" => haimanFerrersOrdered K E (T)
local notation "a'" => haimanFerrersToOrdinary K E (T)
local notation "β" => pullback.snd (b) (nestedHilbertSecondProjection K (k + 1) ((k + 1) + 1))
local notation "γ" => pullback.snd (b)
  (orderedNestedFirstToLarge K k ≫ isospectralToHilbert K (Nat.succ_pos (k + 1)))
local notation "P" => Scheme.Modules.pushforward (a')
local notation "F" => (P).obj (structureModule Y')
local notation "W" => haimanFerrersOrdinaryCanonicalSheaf K E J
local notation "M" => haimanFerrersOrdinaryTwistedDualSheaf K E J
local notation "act" r => (P).map (schemeModuleGlobalScalar (structureModule Y') r)
local notation "dual" r => haimanFerrersTwistedDualScalar K E J r

/-- The ordinary incidence after localization is locally Noetherian, as a
closed subscheme of projective space over the localized Ferrers chart. -/
theorem haimanFerrersOrdinary_isLocallyNoetherian_localization : IsLocallyNoetherian (N') := by
  let : Algebra.FiniteType K A := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords E))
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : IsNoetherianRing T := IsLocalization.isNoetherianRing J T inferInstance
  let : IsLocallyNoetherian _ := LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceToSpec T (k + 1))
  exact LocallyOfFiniteType.isLocallyNoetherian (haimanFerrersOrdinaryToProjective K E T)

variable [Algebra ℚ K]

/-- Any actual localized twisted-dual comparison equivariant for inherited
ordered coefficients is equivariant for every localized ordered function. -/
theorem haimanFerrersTwistedDualIso_scalar_of_inherited
    (e : M ≅ F) (he : ∀ r : Γ(Z, ⊤),
      (dual ((γ).appTop r)) ≫ e.hom = e.hom ≫ (act ((γ).appTop r)))
    (r : Γ(Y', ⊤)) : (dual r) ≫ e.hom = e.hom ≫ (act r) := by
  let : IsAffineHom (β) := haimanFerrersOrdinaryProjection_isAffine K E J
  let : IsPreimmersion (β) := haimanFerrersOrdinaryProjection_isPreimmersion K E J
  let : IsLocallyNoetherian (N') := haimanFerrersOrdinary_isLocallyNoetherian_localization K E J
  let : (structureModule N').IsQuasicoherent := structureModule_isQuasicoherent N'
  let : (structureModule Y').IsQuasicoherent := structureModule_isQuasicoherent Y'
  let : (F).IsQuasicoherent := isQuasicoherent_affinePushforward (a') (structureModule Y')
  let : (schemeModuleInternalHom (F) (structureModule N')).IsQuasicoherent :=
    finiteStructurePushforwardInternalHom_isQuasicoherent (a') (structureModule N')
  let : (W).IsQuasicoherent := relativeExteriorCotangent_isQuasicoherent
    ((β) ≫ nestedHilbertToBase K (k + 1) ((k + 1) + 1)) (2 * ((k + 1) + 1))
  exact orderedNestedLocalizedTwistedDualMap_scalar K k
    (haimanFerrersToOrdinary_isPullback K E (T)).flip (W) e.hom he r

end QtSelection.Geometry.Character
