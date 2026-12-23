import QtSelection.Geometry.Canonical.RelativeDeterminant
import QtSelection.Geometry.Canonical.TopExteriorCoordinate

/-!
# Volume forms from relative differentials

A family of relative differentials on an open subset gives a wedge.
Its integer multiples restrict to smaller open subsets, and
sheafification is linear on the sections. The scheme is a variable,
so the two projective volume forms are direct instances.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable (S : Type u) [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) {m : ℕ}

local notation "Δ" => relativeCotangentPresheaf S f
local notation "E" => relativeExteriorCotangentPresheaf S f m
local notation "L" => relativeExteriorCotangentSheaf S f m

/-- The universal differential on the sections over an open subset, as a derivation over `ℤ`. -/
def relativeSectionDerivation (W : X.Opens) : Derivation ℤ Γ(X, W) ((Δ).obj (op W)) :=
  let D := CommRingCat.KaehlerDifferential.D ((affineBaseSections S f).app (op W))
  Derivation.mk' (AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun r ↦ D.d r) D.d_add)) D.d_mul

theorem relativeSectionDerivation_restrict {W Z : X.Opens} (k : Z ≤ W) (r : Γ(X, W)) :
    (Δ).map (homOfLE k).op (relativeSectionDerivation S f W r) =
      relativeSectionDerivation S f Z (X.presheaf.map (homOfLE k).op r) :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
    (affineBaseSections S f) (homOfLE k).op r

/-- An integer multiple of the wedge of a family of relative differentials. -/
def relativeVolumeForm (s : ℤ) {W : X.Opens} (v : Fin m → (Δ).obj (op W)) : (E).obj (op W) :=
  (s : Γ(X, W)) • ModuleCat.exteriorPower.mk (R := Γ(X, W)) v

theorem relativeVolumeForm_restrict (s : ℤ) {W Z : X.Opens} (k : Z ≤ W)
    (v : Fin m → (Δ).obj (op W)) (v' : Fin m → (Δ).obj (op Z))
    (hv : ∀ j, (Δ).map (homOfLE k).op (v j) = v' j) :
    (E).map (homOfLE k).op (relativeVolumeForm S f s v) = relativeVolumeForm S f s v' := by
  let t := (homOfLE k).op
  have hR : (show (E).obj (op Z) from (E).map t (ModuleCat.exteriorPower.mk (R := Γ(X, W)) v)) =
      ModuleCat.exteriorPower.mk (R := Γ(X, Z)) v' :=
    (exteriorModuleRestrict_mk (X.presheaf.map t) ((Δ).map t) m v).trans
      (congrArg (ModuleCat.exteriorPower.mk (R := Γ(X, Z)) (M := (Δ).obj (op Z))) (funext hv))
  exact ((E).map_smul t (s : Γ(X, W)) _).trans
    (congrArg₂ (fun (l : Γ(X, Z)) (w : (E).obj (op Z)) => l • w)
      (map_intCast (X.presheaf.map t).hom _) hR)

/-- The volume form of a basis, with a sign, generates the sectionwise determinant freely. -/
theorem relativeVolumeForm_bijective_smul {W : X.Opens}
    (b : Module.Basis (Fin m) Γ(X, W) ((Δ).obj (op W))) {v : Fin m → (Δ).obj (op W)} (hv : ⇑b = v)
    (s : ℤˣ) : Function.Bijective fun a : Γ(X, W) => a • relativeVolumeForm S f s v :=
  bijective_smul_sign_smul_ιMulti b hv s

/-- The section of the sheaf of exterior differentials that a sectionwise form gives. -/
def relativeVolume {W : X.Opens} (ω : (E).obj (op W)) : Γ(L, W) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (E)).app (op W) ω

theorem relativeVolume_restrict {W Z : X.Opens} (k : Z ≤ W) (ω : (E).obj (op W)) :
    (L).presheaf.map (homOfLE k).op (relativeVolume S f ω) =
      relativeVolume S f (show (E).obj (op Z) from (E).map (homOfLE k).op ω) :=
  (PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (E))
    (homOfLE k).op ω).symm

theorem relativeVolume_smul {W : X.Opens} (a : Γ(X, W)) (ω : (E).obj (op W)) :
    relativeVolume S f (a • ω) = a • relativeVolume S f ω :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (E)).app
    (op W)).hom.map_smul a ω

end QtSelection.Geometry.Canonical
