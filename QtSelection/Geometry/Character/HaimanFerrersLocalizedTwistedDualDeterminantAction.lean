import QtSelection.Geometry.Character.HaimanFerrersLocalizedTwistedDualDeterminant

/-!
# Ordered scalars on the transported Haiman determinant comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false
set_option maxHeartbeats 750000

private theorem transportTwistedDeterminant_intertwines {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M N : C} {M' N' : D} (e : M ≅ N) (t : F.obj M ≅ M') (d : F.obj N ≅ N')
    (a : M ⟶ M) (b : N ⟶ N) (a' : M' ⟶ M') (b' : N' ⟶ N')
    (ht : F.map a ≫ t.hom = t.hom ≫ a') (he : a ≫ e.hom = e.hom ≫ b)
    (hd : F.map b ≫ d.hom = d.hom ≫ b') :
    a' ≫ (t.symm ≪≫ F.mapIso e ≪≫ d).hom = (t.symm ≪≫ F.mapIso e ≪≫ d).hom ≫ b' := by
  have h' : F.map a ≫ (F.mapIso e).hom = (F.mapIso e).hom ≫ F.map b :=
    (F.map_comp _ _).symm.trans ((F.congr_map he).trans (F.map_comp _ _))
  let h := CommSq.vert_inv (g := t) (h := t) (CommSq.mk ht)
  exact (h.vert_comp ((CommSq.mk h').vert_comp (CommSq.mk hd))).w

set_option hygiene false
local notation "A" => CoordinateRing K (ferrersWords E)
local notation "T" => Localization J
local notation "b" => Spec.algebraMap A (T) ≫ ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
local notation "Z" => orderedNestedFirstScheme K k
local notation "Y'" => haimanFerrersOrdered K E (T)
local notation "a" => orderedNestedFirstToNested K k
local notation "a'" => haimanFerrersToOrdinary K E (T)
local notation "β" => pullback.snd (b) (nestedHilbertSecondProjection K (k + 1) ((k + 1) + 1))
local notation "g" => orderedNestedFirstToLarge K k ≫ isospectralToHilbert K (Nat.succ_pos (k + 1))
local notation "γ" => pullback.snd (b) (g)
local notation "L" => Scheme.Modules.pullback (β)
local notation "M" => orderedNestedTwistedDualSheaf K k
local notation "N" => orderedNestedLargerDeterminantDirectImage K k
local notation "G" => (Scheme.Modules.pullback (g)).obj (hilbertTautologicalDeterminantDualSheaf K ((k + 1) + 1))
local notation "M'" => haimanFerrersOrdinaryTwistedDualSheaf K E J
local notation "actD" r => (Scheme.Modules.pushforward (a)).map (schemeModuleGlobalScalar (G) r)
local notation "actF" r => (Scheme.Modules.pushforward (a')).map (schemeModuleGlobalScalar (structureModule Y') r)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (J : Submonoid (CoordinateRing K (ferrersWords E)))
  [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The named localized twisted dual comparison transports all inherited
ordered coefficient actions. -/
theorem haimanFerrersTwistedDualPullbackIso_hom_scalar (r : Γ(Z, ⊤)) :
    (L).map (orderedNestedTwistedDualScalar K (k := k) r) ≫ (haimanFerrersTwistedDualPullbackIso K E J).hom =
      (haimanFerrersTwistedDualPullbackIso K E J).hom ≫ haimanFerrersTwistedDualScalar K E J ((γ).appTop r) := by
  let X := nestedHilbertScheme K (k + 1) ((k + 1) + 1)
  let E₀ := (Scheme.Modules.pushforward (a)).obj (structureModule Z)
  let W := nestedHilbertCanonicalSheaf K (k + 1)
  let π := nestedHilbertToBase K (k + 1) ((k + 1) + 1)
  let : IsAffineHom (β) := haimanFerrersOrdinaryProjection_isAffine K E J
  let : IsPreimmersion (β) := haimanFerrersOrdinaryProjection_isPreimmersion K E J
  let : (structureModule Z).IsQuasicoherent := structureModule_isQuasicoherent Z
  let : E₀.IsQuasicoherent := isQuasicoherent_affinePushforward (a) (structureModule Z)
  let : W.IsQuasicoherent := relativeExteriorCotangent_isQuasicoherent π (2 * ((k + 1) + 1))
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  let : Flat (a) := orderedNestedFirstToNested_flat_of_smaller_flat K k
  let hproj (U : X.affineOpens) := schemeModuleUnitPushforward_sections_finite_projective (a) U.1 U.2
  let c := haimanFerrersNestedDirectImageBaseChangeIso K E (T)
  let w := haimanFerrersOrdinaryCanonicalPullbackIso K E J
  let t := schemeModuleTwistedDualPullbackPreimmersionIso (β) E₀ W hproj
  let d := (schemeModuleInternalHomFunctor (structureModule (haimanFerrersOrdinary K E T))).mapIso c.symm.op
  have ht : (t ≪≫ schemeModuleTensorCongrIso d w).hom =
      (haimanFerrersTwistedDualPullbackIso K E J).hom := rfl
  let u := (Scheme.Modules.pushforward (a)).map (schemeModuleGlobalScalar (structureModule Z) r)
  let v := (actF ((γ).appTop r))
  have h := schemeModuleTwistedDualPullbackPreimmersionIso_transport_precomp (β) E₀ W hproj c w u v
    (haimanFerrersNestedDirectImageBaseChangeIso_scalar K E (T) r)
  exact (congrArg (fun q : (L).obj (M) ⟶ (M') ↦
    (L).map (schemeModuleTwistedDualPrecomp W u) ≫ q =
      q ≫ schemeModuleTwistedDualPrecomp (haimanFerrersOrdinaryCanonicalSheaf K E J) v) ht).mp h

/-- Transport of the determinant comparison preserves multiplication
by any ordered coefficient inherited from the original ordered scheme. -/
theorem haimanFerrersLocalizedTwistedDualDeterminantIso_scalar (e : M ≅ N) (r : Γ(Z, ⊤))
    (he : orderedNestedTwistedDualScalar K (k := k) r ≫ e.hom =
      e.hom ≫ (Scheme.Modules.pushforward (a)).map (schemeModuleGlobalScalar (G) r)) :
    haimanFerrersTwistedDualScalar K E J ((γ).appTop r) ≫
        (haimanFerrersLocalizedTwistedDualDeterminantIso K E J e).hom =
      (haimanFerrersLocalizedTwistedDualDeterminantIso K E J e).hom ≫
        (Scheme.Modules.pushforward (a')).map (schemeModuleGlobalScalar (structureModule Y') ((γ).appTop r)) := by
  let t := haimanFerrersTwistedDualPullbackIso K E J
  let d := haimanFerrersNestedDeterminantDirectImagePullbackScalarIso K E (T)
  let old := orderedNestedTwistedDualScalar K (k := k) r
  let new := haimanFerrersTwistedDualScalar K E J ((γ).appTop r)
  let det := (Scheme.Modules.pushforward (a)).map (schemeModuleGlobalScalar (G) r)
  let det' := (Scheme.Modules.pushforward (a')).map
    (schemeModuleGlobalScalar (structureModule Y') ((γ).appTop r))
  have ht : (L).map old ≫ t.hom = t.hom ≫ new :=
    haimanFerrersTwistedDualPullbackIso_hom_scalar K E J r
  have hd : (L).map det ≫ d.hom = d.hom ≫ det' :=
    haimanFerrersNestedDeterminantDirectImagePullbackScalarIso_hom_scalar K E (T) r
  unfold haimanFerrersLocalizedTwistedDualDeterminantIso
  exact transportTwistedDeterminant_intertwines (L) e t d old det new det' ht he hd

/-- The transported determinant comparison intertwines the action of every
global coefficient of the localized ordered incidence. -/
theorem haimanFerrersLocalizedTwistedDualDeterminantIso_scalar_all (e : M ≅ N)
    (he : ∀ r : Γ(Z, ⊤), orderedNestedTwistedDualScalar K (k := k) r ≫ e.hom = e.hom ≫ (actD r))
    (r : Γ(Y', ⊤)) :
    haimanFerrersTwistedDualScalar K E J r ≫ (haimanFerrersLocalizedTwistedDualDeterminantIso K E J e).hom =
      (haimanFerrersLocalizedTwistedDualDeterminantIso K E J e).hom ≫ (actF r) :=
  haimanFerrersTwistedDualIso_scalar_of_inherited K E J
    (haimanFerrersLocalizedTwistedDualDeterminantIso K E J e)
    (fun r ↦ haimanFerrersLocalizedTwistedDualDeterminantIso_scalar K E J e r (he r)) r

end QtSelection.Geometry.Character
