import QtSelection.Geometry.MonomialChart.Atlas.AffineChartSectionRestriction
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyResidualRestriction

/-!
# The residual sheaf of a family incidence on an affine chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CommRingCat.of R
local notation "M" => hilbertUniversalResidualModule S a f g hfg
local notation "M'" => Scheme.Modules.restrict (M) j
local notation "inc" => hilbertUniversalFamilyAffineContainment_le S a f g hfg j hj
local notation "L" => AffineFamily.containmentKernel
  (familyOfAffineHilbertPoint S n (j ≫ f)) (familyOfAffineHilbertPoint S m (j ≫ g)) (inc)
local notation "U" => Scheme.Hom.opensRange j
set_option hygiene true

variable (S : Type u) [CommRing S] {X : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of S))
  {n m : ℕ} (f : X ⟶ hilbertScheme S n) (g : X ⟶ hilbertScheme S m)
  (hfg : hilbertUniversalFamilyIdeal S a g ≤ hilbertUniversalFamilyIdeal S a f)
  {R : Type u} [CommRing R] [Algebra S R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)

private abbrev ambientSectionScalars : RingCat := X.ringCatSheaf.obj.obj (op j.opensRange)

private abbrev ambientResidualModule : ModuleCat.{u} (ambientSectionScalars j) := (M).val.obj (op (U))

private def ambientResidualSectionIso :
    (ModuleCat.restrictScalars (affineSpecOpenCoordinateIso j).inv.hom).obj
      (ambientResidualModule S a f g hfg j) ≅ ModuleCat.of R (L) := by
  let r := (affineSpecOpenCoordinateIso j).inv.hom
  let s := (affineSpecOpenCoordinateIso j).hom.hom
  let V := ModuleCat.of R (L)
  have hr : RingHom.id R = s.comp r := by
    apply RingHom.ext
    intro x
    exact (congrArg (fun q : (A) ⟶ (A) ↦ q x) (affineSpecOpenCoordinateIso j).inv_hom_id).symm
  exact (ModuleCat.restrictScalars r).mapIso
      (hilbertUniversalResidualModuleAffineIso S a f g hfg j hj (inc)) ≪≫
    (ModuleCat.restrictScalarsComp'App r s (RingHom.id R) hr V).symm ≪≫
    ModuleCat.restrictScalarsId'App _ rfl V

private def residualGlobalSectionIso : moduleSpecΓFunctor.obj (M') ≅ ModuleCat.of R (L) :=
  affineModuleGlobalSectionsIso j (M) ≪≫ ambientResidualSectionIso S a f g hfg j hj

section Smaller

variable {T : Type u} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower S R T]
  (k : Spec (CommRingCat.of T) ⟶ X) [IsOpenImmersion k] (hk : k ≫ a = Spec.algebraMap S T)
  (h : k = Spec.algebraMap R T ≫ j) (D : (Spec (A)).Opens) (hD : k.opensRange = j ''ᵁ D)

local notation "B" => CommRingCat.of T
local notation "aRT" => algebraMap R T
local notation "incT" => hilbertUniversalFamilyAffineContainment_le S a f g hfg k hk
local notation "L'" => AffineFamily.containmentKernel
  (familyOfAffineHilbertPoint S n (k ≫ f)) (familyOfAffineHilbertPoint S m (k ≫ g)) (incT)

include h in
private def residualSmallerSectionIso
    (D : (Spec (A)).Opens) (hD : k.opensRange = j ''ᵁ D) :
    (modulesSpecToSheaf.obj (M')).obj.obj (op D) ≅
      (ModuleCat.restrictScalars (aRT)).obj (ModuleCat.of T (L')) :=
  let r := (affineSpecOpenCoordinateIso k).inv.hom
  affineModuleSectionsIsoOfFactor j k h D hD (M) ≪≫
    ModuleCat.restrictScalarsComp'App (aRT) r (r.comp (aRT)) rfl (ambientResidualModule S a f g hfg k) ≪≫
    (ModuleCat.restrictScalars (aRT)).mapIso (ambientResidualSectionIso S a f g hfg k hk)

private theorem residualSmallerSectionIso_restrict
    (D : (Spec (A)).Opens) (hD : k.opensRange = j ''ᵁ D)
    (z : moduleSpecΓFunctor.obj (M')) :
    (residualSmallerSectionIso S a f g hfg j k hk h D hD).hom
        ((modulesSpecToSheaf.obj (M')).obj.map D.leTop.op z) =
      hilbertUniversalResidualCoefficient S f g j k h (inc) (incT)
        ((residualGlobalSectionIso S a f g hfg j hj).hom z) :=
  let y : Γ(M, U) := (affineModuleGlobalSectionsIso j (M)).hom z
  (congrArg (fun x : Γ(M, k.opensRange) ↦
    (hilbertUniversalResidualModuleAffineIso S a f g hfg k hk (incT)).hom x)
      (affineModuleSectionsIsoOfFactor_restrict j k h D hD (M) z)).trans
    (hilbertUniversalResidualModuleAffineIso_restrict S a f g hfg j hj k hk h y)

end Smaller

private def coefficientRestrictionScalarsIso (B : Type u) [CommRing B] [Algebra R B]
    (P : Type u) [AddCommGroup P] [Module R P] [Module B P] [IsScalarTower R B P] :
    P ≃ₗ[R] (ModuleCat.restrictScalars (algebraMap R B)).obj (ModuleCat.of B P) where
  __ := Equiv.refl _
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun r x ↦ (IsScalarTower.algebraMap_smul B r x).symm

include hj in
private theorem residualRestriction_isLocalizing :
    IsLocalizing (modulesSpecToSheaf.obj (M')) := by
  intro r
  let T := Localization.Away (r : R)
  let _ : Algebra S T := inferInstance
  let _ : IsScalarTower S R T := inferInstance
  let s := Spec.algebraMap R T
  let k := s ≫ j
  let _ : IsOpenImmersion s := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r : R)))))
    infer_instance
  let _ : IsOpenImmersion k := by
    change IsOpenImmersion (s ≫ j)
    infer_instance
  have hk : k ≫ a = Spec.algebraMap S T := by
    rw [show k = s ≫ j from rfl, Category.assoc, hj]
    change Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S R)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq S R T]
  let D := PrimeSpectrum.basicOpen (r : R)
  have hD : k.opensRange = j ''ᵁ D := by
    change (s ≫ j).opensRange = _
    rw [Scheme.Hom.opensRange_comp]
    exact congrArg (fun W ↦ j ''ᵁ W) (Scheme.Hom.opensRange_localizationAway (R := (A)) r)
  let E := (residualGlobalSectionIso S a f g hfg j hj).toLinearEquiv
  let J₁ := hilbertUniversalFamilyAffineContainment_le S a f g hfg k hk
  let P := AffineFamily.containmentKernel
    (familyOfAffineHilbertPoint S n (k ≫ f)) (familyOfAffineHilbertPoint S m (k ≫ g)) J₁
  let E' := (residualSmallerSectionIso S a f g hfg j k hk rfl D hD).toLinearEquiv ≪≫ₗ
    (coefficientRestrictionScalarsIso T P).symm
  let F := ((modulesSpecToSheaf.obj (M')).obj.map D.leTop.op).hom
  let C := hilbertUniversalResidualCoefficient S f g j k rfl (inc) J₁
  have hC : IsLocalizedModule (.powers (r : R)) C :=
    hilbertUniversalResidualCoefficient_isLocalizedModule S f g j k rfl (inc) J₁ _
  change IsLocalizedModule (.powers (r : R)) F
  apply (IsLocalizedModule.comp_iff_of_bijective_left _ E'.toLinearMap E'.bijective).mp
  have hc : E'.toLinearMap.comp F = C.comp E.toLinearMap := by
    apply LinearMap.ext
    intro z
    exact residualSmallerSectionIso_restrict S a f g hfg j hj k hk rfl D hD z
  rw [hc]
  exact (IsLocalizedModule.comp_iff_of_bijective_right _ E.toLinearMap E.bijective).mpr hC

/-- On each affine open the actual residual sheaf is the tilde of the
kernel between the two finite coordinate algebras. -/
def hilbertUniversalResidualAffineTildeIso : M' ≅ tilde (ModuleCat.of R (L)) :=
  let _ : IsIso (M').fromTildeΓ :=
    (isIso_fromTildeΓ_iff_isLocalizing (M')).mpr (residualRestriction_isLocalizing S a f g hfg j hj)
  (asIso (M').fromTildeΓ).symm ≪≫ (tilde.functor (A)).mapIso (residualGlobalSectionIso S a f g hfg j hj)

end QtSelection.Geometry.MonomialChart.Atlas
