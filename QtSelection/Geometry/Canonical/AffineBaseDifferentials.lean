import QtSelection.Geometry.Canonical.AffineBaseSectionsTower

/-!
# Restricting differentials from the coefficient algebra

The universal differentials of the coefficient ring map into the absolute
differential modules on all opens, naturally with respect to restriction.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (K R : Type u) [CommRing K] [CommRing R] [Algebra K R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

local notation "κ" => CommRingCat.ofHom (algebraMap K R)
local notation "fK" => f ≫ Spec.algebraMap K R
local notation "P" => relativeCotangentPresheaf K (fK)
local notation "rV" U => ((affineBaseSections R f).app U)

/-- Map coefficient-ring differentials to absolute differentials on an open. -/
def affineBaseDifferentialsToSection (U : X.Opensᵒᵖ) :
    CommRingCat.KaehlerDifferential κ ⟶ (ModuleCat.restrictScalars (rV U).hom).obj ((P).obj U) :=
  CommRingCat.KaehlerDifferential.map (g := 𝟙 (CommRingCat.of K)) (g' := rV U)
    (by rw [Category.id_comp, affineBaseSections_comp_algebraMap])

@[simp]
theorem affineBaseDifferentialsToSection_d (U : X.Opensᵒᵖ) (r : R) :
    affineBaseDifferentialsToSection K R f U (CommRingCat.KaehlerDifferential.d (f := κ) r) =
      (CommRingCat.KaehlerDifferential.d
        (f := (affineBaseSections K (fK)).app U) ((rV U) r) : (P).obj U) :=
  CommRingCat.KaehlerDifferential.map_d
    (f := κ) (f' := (affineBaseSections K (fK)).app U) (g := 𝟙 (CommRingCat.of K))
    (g' := rV U) (by rw [Category.id_comp, affineBaseSections_comp_algebraMap]) r

private theorem affineBaseSections_map_apply {U V : X.Opensᵒᵖ} (h : U ⟶ V) (r : R) :
    X.presheaf.map h ((rV U) r) = (rV V) r := by
  have he : (rV V).hom = (X.presheaf.map h).hom.comp (rV U).hom :=
    congrArg CommRingCat.Hom.hom ((affineBaseSections R f).naturality h)
  exact congrArg (fun g : R →+* X.presheaf.obj V => g r) he.symm

/-- Coefficient-ring differentials commute with every restriction of opens. -/
theorem affineBaseDifferentialsToSection_restrict {U V : X.Opensᵒᵖ} (h : U ⟶ V)
    (z : CommRingCat.KaehlerDifferential κ) :
    (P).map h (affineBaseDifferentialsToSection K R f U z) =
      affineBaseDifferentialsToSection K R f V z := by
  let B := CommRingCat.KaehlerDifferential κ
  let D := (ModuleCat.restrictScalars (rV V).hom).obj ((P).obj V)
  let l : B ⟶ D := ModuleCat.ofHom (Y := D) {
    toFun := fun w => (P).map h (affineBaseDifferentialsToSection K R f U w)
    map_add' := by simp
    map_smul' := fun r w => by
      have hr := (affineBaseDifferentialsToSection K R f U).hom.map_smul r w
      change affineBaseDifferentialsToSection K R f U (r • w) =
        (rV U) r • affineBaseDifferentialsToSection K R f U w at hr
      change (P).map h (affineBaseDifferentialsToSection K R f U (r • w)) =
        (rV V) r • (show (P).obj V from
          (P).map h (affineBaseDifferentialsToSection K R f U w))
      rw [hr]
      exact ((P).map_smul h ((rV U) r) _).trans
        (congrArg (fun a : X.presheaf.obj V => a • (show (P).obj V from
          (P).map h (affineBaseDifferentialsToSection K R f U w)))
          (affineBaseSections_map_apply R f h r)) }
  have he : l = affineBaseDifferentialsToSection K R f V := by
    apply CommRingCat.KaehlerDifferential.ext
    intro r
    change (P).map h (affineBaseDifferentialsToSection K R f U (CommRingCat.KaehlerDifferential.d r)) =
      affineBaseDifferentialsToSection K R f V (CommRingCat.KaehlerDifferential.d r)
    rw [affineBaseDifferentialsToSection_d, affineBaseDifferentialsToSection_d]
    exact (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
      (affineBaseSections K (fK)) h ((rV U) r)).trans
        (congrArg (fun a : X.presheaf.obj V =>
          (CommRingCat.KaehlerDifferential.d (f := (affineBaseSections K (fK)).app V) a : (P).obj V))
          (affineBaseSections_map_apply R f h r))
  exact congrArg (fun g : B ⟶ D => g z) he

end QtSelection.Geometry.Canonical
