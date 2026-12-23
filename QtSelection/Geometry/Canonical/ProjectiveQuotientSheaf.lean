import QtSelection.Geometry.Canonical.BasicOpenSheafComparison
import QtSelection.Geometry.Canonical.ProjectiveHomogeneousQuotient
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Sheafification of projective homogeneous quotients

The sectionwise quotient of the ambient structure presheaf by the
closed-subscheme ideal sheafifies to the direct image of the structure
sheaf of the subscheme. For a homogeneous quotient the ideals on standard
charts have the degree-zero localization description.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

variable {X Y : Scheme.{u}}

private theorem isIso_factorThruCoimage_app_of_surjective {P Q : X.PresheafOfModules}
    (a : P ⟶ Q) (U : X.Opens) (h : Function.Surjective (a.app (op U))) :
    IsIso ((Abelian.factorThruCoimage a).app (op U)) := by
  let F := PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)
  have : Epi (F.map a) := (ModuleCat.epi_iff_surjective _).mpr h
  change IsIso (F.map (Abelian.factorThruCoimage a))
  rw [← Abelian.PreservesCoimage.factorThruCoimage_iso_hom F a]
  infer_instance

/-- The ordinary structure sheaf map considered before sheafification. -/
def structurePushforwardPresheafMap (f : Y ⟶ X) :
    (SheafOfModules.unit X.ringCatSheaf).val ⟶
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)).val :=
  (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom).val

/-- The sectionwise quotient of regular functions by the kernel ideal
of the structure map of a closed immersion. -/
def closedImmersionStructureQuotientPresheaf (f : Y ⟶ X) : X.PresheafOfModules :=
  Abelian.coimage (structurePushforwardPresheafMap f)

/-- The map from the quotient presheaf to the actual direct image. -/
def closedImmersionStructureQuotientPresheafHom (f : Y ⟶ X) :
    closedImmersionStructureQuotientPresheaf f ⟶
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)).val :=
  Abelian.factorThruCoimage (structurePushforwardPresheafMap f)

instance isIso_closedImmersionStructureQuotientPresheafHom_app
    (f : Y ⟶ X) [IsClosedImmersion f] (U : X.affineOpens) :
    IsIso ((closedImmersionStructureQuotientPresheafHom f).app (op U.val)) :=
  isIso_factorThruCoimage_app_of_surjective (structurePushforwardPresheafMap f) U.val
    (f.app_surjective U.val U.property)

/-- The sheaf associated with the sectionwise structure quotient by the ideal of `f`. -/
def closedImmersionStructureQuotientSheaf (f : Y ⟶ X) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (closedImmersionStructureQuotientPresheaf f)

/-- Sheafifying the sectionwise structure quotient by a closed immersion's
ideal yields the actual direct image of the closed subscheme structure sheaf. -/
def closedImmersionStructureQuotientSheafifyIso
    (f : Y ⟶ X) [IsClosedImmersion f] :
    closedImmersionStructureQuotientSheaf f ≅
      (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf) := by
  let U (V : X.affineOpens) : X.Opens := V.val
  have hU : Opens.IsBasis (Set.range U) := by
    rw [show Set.range U = {V : X.Opens | IsAffineOpen V} from Subtype.range_coe_subtype]
    exact X.isBasis_affineOpens
  exact sheafificationIsoOfBasis U hU _ _ (closedImmersionStructureQuotientPresheafHom f)
    (fun V => ConcreteCategory.bijective_of_isIso
      ((closedImmersionStructureQuotientPresheafHom f).app (op V.val)))

section Homogeneous

open QtSelection.Algebra HomogeneousLocalization

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] (I : HomogeneousIdeal 𝒜)

local notation "ℬ" => homogeneousQuotientComponent I
local notation "ι" => homogeneousQuotientProjι I

/-- The sheaf of the homogeneous graded quotient, obtained by sheafifying
the sectionwise quotients by the local homogeneous equations. -/
def homogeneousQuotientProjSheaf : (Proj 𝒜).Modules :=
  closedImmersionStructureQuotientSheaf ι

/-- The sheaf of a homogeneous quotient is the native direct image of
the structure sheaf from the corresponding projective closed immersion. -/
def homogeneousQuotientProjSheafIso :
    homogeneousQuotientProjSheaf I ≅
      (Scheme.Modules.pushforward ι).obj (SheafOfModules.unit (Proj ℬ).ringCatSheaf) :=
  closedImmersionStructureQuotientSheafifyIso ι

/-- The local kernel defining the homogeneous quotient sheaf is the
localized homogeneous ideal on every standard affine open. -/
theorem homogeneousQuotientProj_kerChart {d : ℕ} {s : A}
    (hs : s ∈ 𝒜 d) (hd : 0 < d) :
    (RingHom.ker ((ι).app (Proj.basicOpen 𝒜 s)).hom).comap
        (Proj.awayToSection 𝒜 s).hom = homogeneousQuotientChartIdeal I s := by
  apply Ideal.ext
  intro z
  change ((ι).app (Proj.basicOpen 𝒜 s)) (Proj.awayToSection 𝒜 s z) = 0 ↔
    Away.map (homogeneousQuotientMk I) s z = 0
  let e := homogeneousQuotientPushforwardLocalizationIso I hs hd
  have he := congr($(homogeneousQuotientPushforwardLocalizationIso_comp_app I hs hd) z)
  change ((ι).app (Proj.basicOpen 𝒜 s)) (Proj.awayToSection 𝒜 s z) =
    e.hom (Away.map (homogeneousQuotientMk I) s z) at he
  rw [he, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso e.hom).injective]

end Homogeneous

end QtSelection.Geometry.Canonical
