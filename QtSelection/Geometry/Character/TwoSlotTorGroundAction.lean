import QtSelection.Geometry.Character.TwoSlotTorAction
import QtSelection.Geometry.Character.ScalarTwistTensor

/-!
# Ground-scalar operators for two semilinear Tor variables
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

open Character

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]

local notation "C" => ModuleCat.{0} R
local notation "res" => ModuleCat.restrictScalars (algebraMap K R)
local notation "shape" => ComplexShape.down ℕ

variable (σ : R ≃ₐ[K] R)

local notation "twist" => ModuleCat.restrictScalars σ.toRingHom
/-- A ground-linear twist has the same ground-scalar module. -/
def twistGroundIso : twist ⋙ res ≅ res :=
  (ModuleCat.restrictScalarsComp' (algebraMap K R) σ.toRingHom (algebraMap K R)
    (RingHom.ext fun c ↦ (σ.commutes c).symm)).symm

variable (A : ModuleCat R)

local notation "F" => tensorLeft A ⋙ res
local notation "G" => tensorLeft ((twist).obj A) ⋙ res

/-- Tensoring after two scalar twists and forgetting to the ground ring
agrees with the original ground-scalar tensor product. -/
def twoSlotGroundTensorIso : twist ⋙ G ≅ F :=
  (Functor.associator twist (tensorLeft ((twist).obj A)) res).symm ≪≫
    Functor.isoWhiskerRight (scalarTwistTensorLeftIso σ.toRingEquiv A).symm res ≪≫
    Functor.associator (tensorLeft A) twist res ≪≫ Functor.isoWhiskerLeft (tensorLeft A) (twistGroundIso σ)

variable {B : ModuleCat R}
variable (v : A ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj A)
variable (w : B ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj B)

local notation "η" => Functor.whiskerRight ((tensoringLeft C).map v) res
local notation "α" => twoSlotGroundTensorIso σ A

private def groundDerivedTwoSlotAction (d : ℕ) : ((F).leftDerived d).obj B ⟶ ((F).leftDerived d).obj B :=
  (NatTrans.leftDerived (η) d).app B ≫ ((G).leftDerived d).map w ≫
    (leftDerivedTransportIso F twist G (α).symm d).inv.app B

/-- The joint operator on actual polynomial or ring Tor, regarded over
the ground ring on which its automorphism is linear. -/
def groundTwoSlotTorAction (d : ℕ) :
    (res).obj (((Tor C d).obj A).obj B) ⟶ (res).obj (((Tor C d).obj A).obj B) :=
  (leftDerivedPostcompIso (tensorLeft A) res d).inv.app B ≫
    groundDerivedTwoSlotAction σ A v w d ≫ (leftDerivedPostcompIso (tensorLeft A) res d).hom.app B

variable (P : ProjectiveResolution B)

local notation "Fᶜ" => (F).mapHomologicalComplex shape
local notation "Gᶜ" => (G).mapHomologicalComplex shape
local notation "Tᶜ" => (twist).mapHomologicalComplex shape

/-- The native ground-scalar comparison with any projective resolution. -/
def groundTwoSlotTorResolutionIso (d : ℕ) :
    (res).obj (((Tor C d).obj A).obj B) ≅ ((Fᶜ).obj P.complex).homology d :=
  ((leftDerivedPostcompIso (tensorLeft A) res d).app B).symm ≪≫ P.isoLeftDerivedObj F d

/-- The chain lift applies the left action, the right semilinear lift, and
then the actual simultaneous scalar-twist comparison. -/
def groundTensorTwoSlotResolutionAction (φ : P.complex ⟶ (Tᶜ).obj P.complex) :
    (Fᶜ).obj P.complex ⟶ (Fᶜ).obj P.complex :=
  (NatTrans.mapHomologicalComplex (η) shape).app P.complex ≫ (Gᶜ).map φ ≫
    (Functor.mapHomologicalComplexCompIso (α) shape).hom.app P.complex

/-- On a simple tensor the two lifts act in their respective slots. -/
theorem groundTensorTwoSlotResolutionAction_f_tmul
    (φ : P.complex ⟶ (Tᶜ).obj P.complex) (p : ℕ) (x : A) (y : P.complex.X p) :
    (groundTensorTwoSlotResolutionAction σ A v P φ).f p (x ⊗ₜ[R] y) =
      (show A from v x) ⊗ₜ[R] (show P.complex.X p from φ.f p y) := by
  rfl

/-- The natural Tor operator acts through the joint chain lift after
restriction to the ground ring. -/
theorem groundTwoSlotTorAction_resolutionIso
    (φ : P.complex ⟶ (Tᶜ).obj P.complex)
    (hφ : φ.f 0 ≫ (twist).map (P.π.f 0) = P.π.f 0 ≫ w) (d : ℕ) :
    groundTwoSlotTorAction σ A v w d ≫ (groundTwoSlotTorResolutionIso A P d).hom =
      (groundTwoSlotTorResolutionIso A P d).hom ≫
        HomologicalComplex.homologyMap (groundTensorTwoSlotResolutionAction σ A v P φ) d := by
  let e := (leftDerivedPostcompIso (tensorLeft A) res d).app B
  let P' := (twist).mapProjectiveResolution P
  have hLift : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ w := by
    rw [pointTwistProjectiveResolution_π_f_zero]
    exact hφ
  have hv := P.leftDerived_app_eq (η) d
  have hw := ProjectiveResolution.isoLeftDerivedObj_hom_naturality w P P' φ hLift G d
  change (e.inv ≫ groundDerivedTwoSlotAction σ A v w d ≫ e.hom) ≫
      (e.inv ≫ (P.isoLeftDerivedObj F d).hom) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc, groundTwoSlotTorResolutionIso, Iso.trans_hom,
    Iso.symm_hom, groundDerivedTwoSlotAction]
  rw [leftDerivedTransportIso_inv_comp, ← Category.assoc ((G).leftDerived d |>.map w), hw,
    ← Category.assoc ((NatTrans.leftDerived (η) d).app B), hv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, groundTensorTwoSlotResolutionAction,
    HomologicalComplex.homologyMap_comp]
  rfl

end QtSelection.Geometry.Koszul
