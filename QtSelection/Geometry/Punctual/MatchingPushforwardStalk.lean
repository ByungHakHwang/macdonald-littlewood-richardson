import Mathlib.AlgebraicGeometry.Spec

/-!
# Stalks of affine pushforwards and localization of quotient rings
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open TopCat.Presheaf

namespace QtSelection.Geometry.Punctual

universe u

section Pushforward

variable (R S : CommRingCat.{u}) [Algebra R S] (p : PrimeSpectrum R)

/-- The stalk of the pushforward of the affine structure sheaf along the
map of spectra associated to `R →+* S`. -/
abbrev affinePushforwardStalk : CommRingCat.{u} :=
  (Spec.topMap (CommRingCat.ofHom (algebraMap R S)) _*
    (Spec.structureSheaf S).1).stalk p

local notation "T" => affinePushforwardStalk R S p
local notation "M" => Algebra.algebraMapSubmonoid S p.asIdeal.primeCompl
local notation "numerator" => StructureSheaf.toPushforwardStalkAlgHom R S p

private local instance affinePushforwardStalkSourceAlgebra : Algebra S T :=
  (numerator).toRingHom.toAlgebra

private local instance affinePushforwardStalkScalarTower : IsScalarTower R S T :=
  IsScalarTower.of_algebraMap_eq (fun r ↦ ((numerator).commutes r).symm)

private theorem affinePushforwardStalk_isLocalization : IsLocalization M T := by
  apply isLocalizedModule_iff_isLocalization.mp
  suffices IsScalarTower.toAlgHom R S T = numerator by rw [this]; infer_instance
  apply AlgHom.ext
  intro x
  rfl

/-- The affine pushforward stalk is the coordinate algebra localized at the
images of all base elements outside the prime. -/
def affinePushforwardStalkEquiv : T ≃ₐ[R] Localization M :=
  letI := affinePushforwardStalk_isLocalization R S p
  (IsLocalization.algEquiv M T (Localization M)).restrictScalars R

@[simp]
theorem affinePushforwardStalkEquiv_numerator (s : S) :
    affinePushforwardStalkEquiv R S p (numerator s) = algebraMap S (Localization M) s := by
  let := affinePushforwardStalk_isLocalization R S p
  exact (IsLocalization.algEquiv M T (Localization M)).commutes s

@[simp]
theorem affinePushforwardStalkEquiv_symm_numerator (s : S) :
    (affinePushforwardStalkEquiv R S p).symm (algebraMap S (Localization M) s) = numerator s := by
  apply (affinePushforwardStalkEquiv R S p).injective
  rw [AlgEquiv.apply_symm_apply, affinePushforwardStalkEquiv_numerator]

/-- The base prime localization acts through the actual map of structure sheaf stalks. -/
def affinePushforwardStalkBaseMap : Localization.AtPrime p.asIdeal →+* T :=
  ((TopCat.Presheaf.stalkFunctor CommRingCat p).map
    (Spec.sheafedSpaceMap (CommRingCat.ofHom (algebraMap R S))).hom.c).hom.comp
      (StructureSheaf.stalkIso R p).toRingHom

@[simp]
theorem affinePushforwardStalkBaseMap_algebraMap (r : R) :
    affinePushforwardStalkBaseMap R S p (algebraMap R (Localization.AtPrime p.asIdeal) r) =
      algebraMap R T r := by
  let f := CommRingCat.ofHom (algebraMap R S)
  let ψ := (TopCat.Presheaf.stalkFunctor CommRingCat p).map (Spec.sheafedSpaceMap f).hom.c
  have h := congrArg (fun g : R ⟶ T ↦ g r) (StructureSheaf.toPushforwardStalk_comp f p).symm
  change ψ (StructureSheaf.toStalk R p r) = algebraMap R T r at h
  change ψ (StructureSheaf.stalkIso R p (algebraMap R (Localization.AtPrime p.asIdeal) r)) =
    algebraMap R T r
  exact Eq.trans (congrArg (fun x ↦ ψ x) ((StructureSheaf.stalkIso R p).commutes r)) h

instance affinePushforwardStalkAtPrimeAlgebra : Algebra (Localization.AtPrime p.asIdeal) T :=
  (affinePushforwardStalkBaseMap R S p).toAlgebra

instance affinePushforwardStalkAtPrimeScalarTower :
    IsScalarTower R (Localization.AtPrime p.asIdeal) T :=
  IsScalarTower.of_algebraMap_eq (fun r ↦ (affinePushforwardStalkBaseMap_algebraMap R S p r).symm)

/-- The affine pushforward stalk equivalence preserves the action of the base structure stalk. -/
def affinePushforwardStalkAtPrimeEquiv : T ≃ₐ[Localization.AtPrime p.asIdeal] Localization M :=
  (affinePushforwardStalkEquiv R S p).extendScalarsOfIsLocalization
    (Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl

@[simp]
theorem affinePushforwardStalkAtPrimeEquiv_numerator (s : S) :
    affinePushforwardStalkAtPrimeEquiv R S p (numerator s) = algebraMap S (Localization M) s :=
  affinePushforwardStalkEquiv_numerator R S p s

@[simp]
theorem affinePushforwardStalkAtPrimeEquiv_baseMap (r : Localization.AtPrime p.asIdeal) :
    affinePushforwardStalkAtPrimeEquiv R S p (affinePushforwardStalkBaseMap R S p r) =
      algebraMap (Localization.AtPrime p.asIdeal) (Localization M) r :=
  (affinePushforwardStalkAtPrimeEquiv R S p).commutes r

end Pushforward

section Quotient

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
variable (N : Submonoid R) (I : Ideal S)

local notation "A" => Localization (Algebra.algebraMapSubmonoid S N)
local notation "Q" => S ⧸ I
local notation "J" => I.map (algebraMap S A)
local notation "M" => Algebra.algebraMapSubmonoid Q N

private local instance localizedIdealQuotientScalarTower : IsScalarTower R Q (A ⧸ J) :=
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

private theorem localizedIdealQuotient_isLocalization : IsLocalization M (A ⧸ J) := by
  have h : Algebra.algebraMapSubmonoid Q (Algebra.algebraMapSubmonoid S N) = M :=
    Algebra.algebraMapSubmonoid_map_eq N (Ideal.Quotient.mkₐ R I)
  rw [← h]
  infer_instance

/-- Extending an ideal by localization and then taking the quotient agrees
with localizing the quotient at the same base denominators. -/
def localizedIdealQuotientEquiv : Localization M ≃ₐ[R] (A ⧸ J) :=
  letI := localizedIdealQuotient_isLocalization R S N I
  (IsLocalization.algEquiv M (Localization M) (A ⧸ J)).restrictScalars R

@[simp]
theorem localizedIdealQuotientEquiv_numerator (s : S) :
    localizedIdealQuotientEquiv R S N I (algebraMap Q (Localization M) (Ideal.Quotient.mk I s)) =
      Ideal.Quotient.mk J (algebraMap S A s) := by
  let := localizedIdealQuotient_isLocalization R S N I
  exact (IsLocalization.algEquiv M (Localization M) (A ⧸ J)).commutes (Ideal.Quotient.mk I s)

/-- The quotient localization comparison preserves the localized base scalars. -/
def localizedIdealQuotientEquivOverLocalization :
    Localization M ≃ₐ[Localization N] (A ⧸ J) :=
  (localizedIdealQuotientEquiv R S N I).extendScalarsOfIsLocalization (Localization N) N

@[simp]
theorem localizedIdealQuotientEquivOverLocalization_numerator (s : S) :
    localizedIdealQuotientEquivOverLocalization R S N I
        (algebraMap Q (Localization M) (Ideal.Quotient.mk I s)) =
      Ideal.Quotient.mk J (algebraMap S A s) :=
  localizedIdealQuotientEquiv_numerator R S N I s

end Quotient

end QtSelection.Geometry.Punctual
