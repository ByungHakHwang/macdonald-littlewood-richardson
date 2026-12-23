import QtSelection.Geometry.Character.HaimanFerrersNestedDirectImageBaseChange
import QtSelection.Geometry.Canonical.SchemeModuleTwistedDualPullbackPreimmersion
import QtSelection.Geometry.Canonical.AffinePushforwardFiniteProjective
import QtSelection.Geometry.Canonical.RelativeExteriorLocalization
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualGlobalDeterminant

/-!
# The actual twisted dual on the localized Haiman incidence
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (J : Submonoid (CoordinateRing K (ferrersWords E)))

local notation "A" => CoordinateRing K (ferrersWords E)
local notation "T" => Localization J
local notation "g" => Spec.algebraMap A (T)
local notation "j" => ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
local notation "p₂" => nestedHilbertSecondProjection K (k + 1) ((k + 1) + 1)
local notation "z" => (g) ≫ (j)
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "N'" => haimanFerrersOrdinary K E (T)
local notation "Z" => orderedNestedFirstScheme K k
local notation "Y'" => haimanFerrersOrdered K E (T)
local notation "a" => orderedNestedFirstToNested K k
local notation "a'" => haimanFerrersToOrdinary K E (T)
local notation "β" => pullback.snd (z) (p₂)
local notation "π" => nestedHilbertToBase K (k + 1) ((k + 1) + 1)
local notation "O[" X "]" => structureModule (X)

/-- The structure module is quasicoherent on any scheme. -/
theorem structureModule_isQuasicoherent (X : Scheme.{u}) : (O[X]).IsQuasicoherent := by
  apply Scheme.Modules.isQuasicoherent_of_affineSpecRestrictions
  intro U hU
  let e := Scheme.Modules.restrictUnitIso hU.fromSpec
  let h := (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    (tildeSelf (R := Γ(X, U))) (inferInstanceAs ((tilde (ModuleCat.of Γ(X, U) Γ(X, U))).IsQuasicoherent))
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso e.symm h

omit [Algebra ℚ K] in
/-- The projection from the localized ordinary incidence is affine. -/
theorem haimanFerrersOrdinaryProjection_isAffine : IsAffineHom (β) := by
  let b := hilbertToBase K ((k + 1) + 1)
  let _ : IsAffineHom ((z) ≫ b) := isAffineHom_of_isAffine _
  let _ : IsAffineHom (z) := IsAffineHom.of_comp (z) b
  exact MorphismProperty.pullback_snd (z) (p₂) (inferInstance : IsAffineHom (z))

omit [Algebra ℚ K] in
/-- The localized ordinary incidence maps to the original incidence by a preimmersion. -/
theorem haimanFerrersOrdinaryProjection_isPreimmersion : IsPreimmersion (β) := by
  let _ : IsPreimmersion (g) := IsPreimmersion.of_isLocalization J
  infer_instance

/-- The exterior cotangent sheaf of the localized ordinary incidence,
relative to the original ground field and in the nested dimension. -/
def haimanFerrersOrdinaryCanonicalSheaf : (N').Modules :=
  relativeExteriorCotangentSheaf K ((β) ≫ (π)) (2 * ((k + 1) + 1))

/-- The ordinary nested canonical sheaf pulls back to the relative
exterior cotangent sheaf on the actual localized ordinary incidence. -/
def haimanFerrersOrdinaryCanonicalPullbackIso :
    (Scheme.Modules.pullback (β)).obj (nestedHilbertCanonicalSheaf K (k + 1)) ≅
      haimanFerrersOrdinaryCanonicalSheaf K E J := by
  let C := pullback (j) (p₂)
  let i : C ⟶ (N) := pullback.snd (j) (p₂)
  let p : C ⟶ Spec (CommRingCat.of A) := pullback.fst (j) (p₂)
  let q := pullback.snd (g) p
  let e : pullback (g) p ≅ (N') :=
    ((IsPullback.of_hasPullback (g) p).flip.paste_horiz
      (IsPullback.of_hasPullback (j) (p₂)).flip).flip.isoPullback
  let t := e.inv
  have he : e.hom ≫ (β) = q ≫ i := by
    exact IsPullback.isoPullback_hom_snd _
  have ht : t ≫ q ≫ i = (β) := by
    rw [← he, Iso.inv_hom_id_assoc]
  let d := 2 * ((k + 1) + 1)
  let W := nestedHilbertCanonicalSheaf K (k + 1)
  let W₀ := relativeExteriorCotangentSheaf K (i ≫ (π)) d
  let W₁ := relativeExteriorCotangentSheaf K (q ≫ (i ≫ (π))) d
  let e₀ : (Scheme.Modules.pullback i).obj W ≅ W₀ :=
    ((Scheme.Modules.restrictFunctorIsoPullback i).app W).symm ≪≫
      (relativeExteriorCotangentSheafRestrictIso K i (π) d).symm
  have hGround : t ≫ q ≫ i ≫ (π) = (β) ≫ (π) := by
    rw [← Category.assoc q i (π), ← Category.assoc, ht]
  exact (Scheme.Modules.pullbackCongr ht.symm).app W ≪≫
    (Scheme.Modules.pullbackComp t (q ≫ i)).symm.app W ≪≫
    (Scheme.Modules.pullback t).mapIso ((Scheme.Modules.pullbackComp q i).symm.app W ≪≫
      (Scheme.Modules.pullback q).mapIso e₀ ≪≫
      relativeExteriorCotangentPullbackLocalizationIso p J (i ≫ (π)) d) ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback t).app W₁).symm ≪≫
    (relativeExteriorCotangentSheafRestrictIso K t (q ≫ i ≫ (π)) d).symm ≪≫
    eqToIso (congrArg (fun h ↦ relativeExteriorCotangentSheaf K h d) hGround)

variable [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The localized ordinary incidence carries the dual of the actual finite
ordered direct image, twisted by its absolute canonical module. -/
def haimanFerrersOrdinaryTwistedDualSheaf : (N').Modules :=
  schemeModuleTensor
    (schemeModuleInternalHom ((Scheme.Modules.pushforward (a')).obj (O[Y'])) (O[N']))
    (haimanFerrersOrdinaryCanonicalSheaf K E J)

/-- Pullback from the ordinary nested scheme identifies its globally defined
twisted dual with the actual localized Haiman twisted dual. -/
def haimanFerrersTwistedDualPullbackIso :
    (Scheme.Modules.pullback (β)).obj (orderedNestedTwistedDualSheaf K k) ≅
      haimanFerrersOrdinaryTwistedDualSheaf K E J := by
  let E₀ := (Scheme.Modules.pushforward (a)).obj (O[Z])
  let W := nestedHilbertCanonicalSheaf K (k + 1)
  let _ : IsAffineHom (β) := haimanFerrersOrdinaryProjection_isAffine K E J
  let _ : IsPreimmersion (β) := haimanFerrersOrdinaryProjection_isPreimmersion K E J
  let _ : (O[Z]).IsQuasicoherent := structureModule_isQuasicoherent Z
  let _ : E₀.IsQuasicoherent := isQuasicoherent_affinePushforward (a) (O[Z])
  let _ : W.IsQuasicoherent := relativeExteriorCotangent_isQuasicoherent (π) (2 * ((k + 1) + 1))
  let _ : IsLocallyNoetherian (N) := LocallyOfFiniteType.isLocallyNoetherian (π)
  let _ : Flat (a) := orderedNestedFirstToNested_flat_of_smaller_flat K k
  let t := schemeModuleTwistedDualPullbackPreimmersionIso (β) E₀ W (fun U ↦
    schemeModuleUnitPushforward_sections_finite_projective (a) U.1 U.2)
  let d := (schemeModuleInternalHomFunctor (O[N'])).mapIso
    (haimanFerrersNestedDirectImageBaseChangeIso K E (T)).symm.op
  exact t ≪≫ schemeModuleTensorCongrIso d (haimanFerrersOrdinaryCanonicalPullbackIso K E J)

end QtSelection.Geometry.Character
