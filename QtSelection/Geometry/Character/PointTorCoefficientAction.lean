import QtSelection.Geometry.Character.LeftDerivedTransport
import QtSelection.Geometry.Character.PointTensorScalarTwist
import QtSelection.Geometry.Character.PointTorFlatBaseChange
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Semilinear actions on point Tor over the point coefficient ring
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Koszul

open Character

universe u

set_option quotPrecheck false

local notation "shape" => ComplexShape.down ℕ

attribute [local instance] Koszul.extendScalarsAdditive

private abbrev coefficientExtend {B C : Type u} [CommRing B] [CommRing C] (k : B →+* C) :
    ModuleCat.{u} B ⥤ ModuleCat.{u} C := ModuleCat.extendScalars k

private abbrev coefficientRestrict {B C : Type u} [CommRing B] [CommRing C] (k : B →+* C) :
    ModuleCat.{u} C ⥤ ModuleCat.{u} B := ModuleCat.restrictScalars k

section Action

variable {R A : Type u} [CommRing R] [CommRing A]
variable (k : R →+* A) (a : R ≃+* R) (hk : ∀ r, k (a r) = k r)

local notation "F" => coefficientExtend k
local notation "T" => coefficientRestrict a.toRingHom
local notation "Fᶜ" => (F).mapHomologicalComplex shape
local notation "Tᶜ" => (T).mapHomologicalComplex shape

/-- Twisting the base module by a point-preserving automorphism has the
same derived fibre, over the point coefficient ring. -/
def pointTorOverTwistIso (d : ℕ) : T ⋙ pointTorOver k d ≅ pointTorOver k d :=
  (leftDerivedTransportIso F T F (pointCoefficientTwistIso k a hk).symm d).symm

/-- A semilinear endomorphism fixing the point induces a coefficient-linear
endomorphism of the derived fibre. -/
def pointTorOverSemilinearAction {M : ModuleCat.{u} R} (v : M ⟶ (T).obj M) (d : ℕ) :
    (pointTorOver k d).obj M ⟶ (pointTorOver k d).obj M :=
  (pointTorOver k d).map v ≫ (pointTorOverTwistIso k a hk d).hom.app M

variable {M : ModuleCat.{u} R} (P : ProjectiveResolution M)

/-- The coefficient tensor of a semilinear chain map is an endomorphism of
the point tensor complex. -/
def pointCoefficientTensorAction (φ : P.complex ⟶ (Tᶜ).obj P.complex) :
    (Fᶜ).obj P.complex ⟶ (Fᶜ).obj P.complex :=
  (Fᶜ).map φ ≫ (Functor.mapHomologicalComplexCompIso (pointCoefficientTwistIso k a hk) shape).hom.app P.complex

/-- The semilinear action on actual point Tor is computed by tensoring any
lift of the semilinear map to a projective resolution. -/
@[reassoc]
theorem pointTorOverSemilinearAction_isoLeftDerivedObj
    (v : M ⟶ (T).obj M) (φ : P.complex ⟶ (Tᶜ).obj P.complex)
    (hφ : φ.f 0 ≫ (T).map (P.π.f 0) = P.π.f 0 ≫ v) (d : ℕ) :
    pointTorOverSemilinearAction k a hk v d ≫ (P.isoLeftDerivedObj F d).hom =
      (P.isoLeftDerivedObj F d).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) shape d).map
          (pointCoefficientTensorAction k a hk P φ) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} A) shape d
  let Q := (T).mapProjectiveResolution P
  have hLift : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ v := by
    rw [mapProjectiveResolution_π_f_zero]
    exact hφ
  change (((F).leftDerived d).map v ≫
    (leftDerivedTransportIso F T F (pointCoefficientTwistIso k a hk).symm d).inv.app M) ≫
      (P.isoLeftDerivedObj F d).hom =
      (P.isoLeftDerivedObj F d).hom ≫ H.map _
  rw [Category.assoc, leftDerivedTransportIso_inv_comp,
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality_assoc v P Q φ hLift F d]
  change (P.isoLeftDerivedObj F d).hom ≫ H.map ((Fᶜ).map φ) ≫
    H.map ((Functor.mapHomologicalComplexCompIso (pointCoefficientTwistIso k a hk) shape).hom.app P.complex) = _
  rw [← H.map_comp]
  rfl

end Action

section BaseChange

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
variable (f : R →+* S) (g : S →+* A) (hf : f.Flat)

local notation "E" => coefficientExtend f
local notation "F₁" => coefficientExtend (g.comp f)
local notation "F₂" => coefficientExtend g

/-- Flat scalar extension carries a projective resolution to a projective
resolution of the extended module. -/
def pointTorFlatBaseChangeResolution {M : ModuleCat.{u} R} (P : ProjectiveResolution M) :
    ProjectiveResolution ((E).obj M) := by
  let : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : (E).PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  exact (E).mapProjectiveResolution P

@[simp]
theorem pointTorFlatBaseChangeResolution_π_f_zero {M : ModuleCat.{u} R} (P : ProjectiveResolution M) :
    (pointTorFlatBaseChangeResolution f hf P).π.f 0 = (E).map (P.π.f 0) := by
  let : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : (E).PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  exact mapProjectiveResolution_π_f_zero E P

/-- The chosen flat base change isomorphism is computed by the repeated
tensor product identification on a projective resolution. -/
@[reassoc]
theorem pointTorOver_flatBaseChange_hom_comp {M : ModuleCat.{u} R} (P : ProjectiveResolution M) (d : ℕ) :
    (pointTorOver_flatBaseChange f g hf d).hom.app M ≫
      ((pointTorFlatBaseChangeResolution f hf P).isoLeftDerivedObj F₂ d).hom =
      (P.isoLeftDerivedObj F₁ d).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) shape d).map
          ((Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm shape).inv.app
            P.complex) := by
  let : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : (E).PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  exact leftDerivedTransportIso_hom_comp F₁ E F₂ (ModuleCat.extendScalarsComp f g) d P

end BaseChange

end QtSelection.Geometry.Koszul
