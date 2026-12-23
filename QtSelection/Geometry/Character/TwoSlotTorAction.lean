import QtSelection.Geometry.Character.LeftDerivedTransport
import QtSelection.Geometry.Character.LeftDerivedPostcomposition
import QtSelection.Geometry.Character.TorPointTwist

/-!
# Simultaneous semilinear actions on the two variables of native Tor
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits

namespace QtSelection.Geometry.Koszul

open Character

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private abbrev TwoSlotModuleCategory (R : Type u) [CommRing R] := ModuleCat.{u} R

variable {R : Type u} [CommRing R] (σ : R ≃+* R)

local notation "C" => TwoSlotModuleCategory R
local notation "twist" => ModuleCat.restrictScalars σ.toRingHom
local notation "shape" => ComplexShape.down ℕ

variable (A : ModuleCat.{u} R)

local notation "F" => tensorLeft A
local notation "F'" => tensorLeft ((twist).obj A)

variable (α : ModuleCat.restrictScalars.{u} σ.toRingHom ⋙
    tensorLeft ((ModuleCat.restrictScalars.{u} σ.toRingHom).obj A) ≅
      tensorLeft A ⋙ ModuleCat.restrictScalars.{u} σ.toRingHom)

/-- Twisting both variables of native Tor gives the corresponding scalar
twist of the untwisted Tor. -/
def torTwoSlotTwistIso (d : ℕ) :
    twist ⋙ (Tor C d).obj ((twist).obj A) ≅ (Tor C d).obj A ⋙ twist :=
  (leftDerivedTransportIso (F ⋙ twist) twist F' α.symm d).symm ≪≫
    leftDerivedPostcompIso F twist d

local notation "G" => (F).mapHomologicalComplex shape
local notation "G'" => (F').mapHomologicalComplex shape
local notation "T" => (twist).mapHomologicalComplex shape

private def torTwoSlotComplexTwistIso (X : ChainComplex C ℕ) :
    (G').obj ((T).obj X) ≅ (T).obj ((G).obj X) :=
  (Functor.mapHomologicalComplexCompIso α shape).app X ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ twist)) shape).symm.app X

private theorem torTwoSlotTwistIso_hom_comp {B : ModuleCat.{u} R} (P : ProjectiveResolution B) (d : ℕ) :
    (torTwoSlotTwistIso σ A α d).hom.app B ≫ (twist).map (P.isoLeftDerivedObj F d).hom =
      (((twist).mapProjectiveResolution P).isoLeftDerivedObj F' d).hom ≫
        HomologicalComplex.homologyMap (torTwoSlotComplexTwistIso σ A α P.complex).hom d ≫
        (homologyPostcompIso twist d).hom.app ((G).obj P.complex) := by
  let H := HomologicalComplex.homologyFunctor C shape d
  let p := leftDerivedTransportIso (F ⋙ twist) twist F' α.symm d
  let q := leftDerivedPostcompIso F twist d
  have hp := leftDerivedTransportIso_inv_comp (F ⋙ twist) twist F' α.symm d P
  have hq := leftDerivedPostcompIso_hom_comp F twist P d
  change (p.inv.app B ≫ q.hom.app B) ≫ (twist).map (P.isoLeftDerivedObj F d).hom =
    (((twist).mapProjectiveResolution P).isoLeftDerivedObj F' d).hom ≫
      H.map (torTwoSlotComplexTwistIso σ A α P.complex).hom ≫
        (homologyPostcompIso twist d).hom.app ((G).obj P.complex)
  rw [Category.assoc, hq, ← Category.assoc, hp, Category.assoc]
  let k := (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ twist)) shape).symm.app P.complex
  let t := (Functor.mapHomologicalComplexCompIso α shape).app P.complex
  change _ ≫ H.map t.hom ≫ (H.map k.hom ≫ (homologyPostcompIso twist d).hom.app ((G).obj P.complex)) =
    _ ≫ H.map (t.hom ≫ k.hom) ≫ (homologyPostcompIso twist d).hom.app ((G).obj P.complex)
  simp only [Functor.map_comp, Category.assoc]

variable {B : ModuleCat.{u} R}

/-- Native semilinear Tor for semilinear actions in both variables. -/
def torTwoSlotSemilinearAction (v : A ⟶ (twist).obj A) (w : B ⟶ (twist).obj B) (d : ℕ) :
    ((Tor C d).obj A).obj B ⟶ (twist).obj (((Tor C d).obj A).obj B) :=
  ((Tor C d).map v).app B ≫ ((Tor C d).obj ((twist).obj A)).map w ≫
    (torTwoSlotTwistIso σ A α d).hom.app B

variable (P : ProjectiveResolution B)

/-- Tensoring compatible semilinear lifts gives the chain action computing
both variable actions. -/
def tensorTwoSlotResolutionAction (v : A ⟶ (twist).obj A)
    (φ : P.complex ⟶ (T).obj P.complex) :
    (G).obj P.complex ⟶ (T).obj ((G).obj P.complex) :=
  (NatTrans.mapHomologicalComplex ((tensoringLeft C).map v) shape).app P.complex ≫
    (G').map φ ≫ (torTwoSlotComplexTwistIso σ A α P.complex).hom

/-- The native Tor action in both variables is computed by the corresponding
chain action of any compatible projective resolution. -/
theorem torTwoSlotSemilinearAction_isoLeftDerivedObj
    (v : A ⟶ (twist).obj A) (w : B ⟶ (twist).obj B)
    (φ : P.complex ⟶ (T).obj P.complex)
    (hφ : φ.f 0 ≫ (twist).map (P.π.f 0) = P.π.f 0 ≫ w) (d : ℕ) :
    torTwoSlotSemilinearAction σ A α v w d ≫ (twist).map (P.isoLeftDerivedObj F d).hom =
      (P.isoLeftDerivedObj F d).hom ≫
        HomologicalComplex.homologyMap (tensorTwoSlotResolutionAction σ A α P v φ) d ≫
        (homologyPostcompIso twist d).hom.app ((G).obj P.complex) := by
  let P' := (twist).mapProjectiveResolution P
  let η := (tensoringLeft C).map v
  have hLift : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ w := by
    rw [pointTwistProjectiveResolution_π_f_zero]
    exact hφ
  have hw := ProjectiveResolution.isoLeftDerivedObj_hom_naturality w P P' φ hLift F' d
  have hv := P.leftDerived_app_eq η d
  change ((NatTrans.leftDerived η d).app B ≫ ((F').leftDerived d).map w ≫
      (torTwoSlotTwistIso σ A α d).hom.app B) ≫ (twist).map (P.isoLeftDerivedObj F d).hom = _
  rw [Category.assoc, Category.assoc, torTwoSlotTwistIso_hom_comp, ← Category.assoc (((F').leftDerived d).map w), hw]
  rw [← Category.assoc ((NatTrans.leftDerived η d).app B), hv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorTwoSlotResolutionAction,
    HomologicalComplex.homologyMap_comp]
  rfl

end QtSelection.Geometry.Koszul
