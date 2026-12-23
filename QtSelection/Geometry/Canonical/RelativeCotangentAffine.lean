import QtSelection.Geometry.Canonical.BasicOpenSheafComparison
import QtSelection.Geometry.Canonical.RelativeCotangent
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Relative differentials on basic opens of affine schemes
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable (S : Type u) [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S))

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the relative cotangent presheaf to a basic open of an
affine open is the localization of the source module at the defining section. -/
theorem relativeCotangentPresheaf_isLocalizedModule_basicOpen {U : X.Opens}
    (hU : IsAffineOpen U) (r : Γ(X, U)) :
    IsLocalizedModule.Away r
      ((relativeCotangentPresheaf S f).map (homOfLE (X.basicOpen_le r)).op).hom := by
  let A := Γ(X, U)
  let B := Γ(X, X.basicOpen r)
  let a := ((affineBaseSections S f).app (op U)).hom
  let b := ((affineBaseSections S f).app (op (X.basicOpen r))).hom
  let g := (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
  let : Algebra S A := a.toAlgebra
  let : Algebra S B := b.toAlgebra
  let : Algebra A B := g.toAlgebra
  have halg : b = g.comp a := by
    have h := (affineBaseSections S f).naturality (homOfLE (X.basicOpen_le r)).op
    exact congrArg CommRingCat.Hom.hom h
  let : IsScalarTower S A B := IsScalarTower.of_algebraMap_eq' halg
  let : IsLocalization.Away r B := hU.isLocalization_basicOpen r
  exact KaehlerDifferential.isLocalizedModule_map S A B (Submonoid.powers r)

set_option backward.isDefEq.respectTransparency false in
/-- On a basic open of an affine open, the cotangent module is obtained by
tensoring the original cotangent module with the ring of sections. -/
def relativeCotangentPresheaf_basicOpenEquiv {U : X.Opens} (hU : IsAffineOpen U)
    (r : Γ(X, U)) :
    Γ(X, X.basicOpen r) ⊗[Γ(X, U)] (relativeCotangentPresheaf S f).obj (op U) ≃ₗ[Γ(X, X.basicOpen r)]
      (relativeCotangentPresheaf S f).obj (op (X.basicOpen r)) := by
  let : IsLocalization.Away r Γ(X, X.basicOpen r) := hU.isLocalization_basicOpen r
  let M := relativeCotangentPresheaf S f
  let N := M.obj (op (X.basicOpen r))
  let : Module Γ(X, U) N := Module.compHom N (algebraMap Γ(X, U) Γ(X, X.basicOpen r))
  let : IsScalarTower Γ(X, U) Γ(X, X.basicOpen r) N :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let g : M.obj (op U) →ₗ[Γ(X, U)] N :=
    (M.map (homOfLE (X.basicOpen_le r)).op).hom
  let : IsLocalizedModule.Away r g := relativeCotangentPresheaf_isLocalizedModule_basicOpen S f hU r
  exact (IsLocalizedModule.isBaseChange (Submonoid.powers r) Γ(X, X.basicOpen r) g).equiv

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem relativeCotangentPresheaf_basicOpenEquiv_tmul {U : X.Opens} (hU : IsAffineOpen U)
    (r : Γ(X, U)) (a : Γ(X, X.basicOpen r)) (w : (relativeCotangentPresheaf S f).obj (op U)) :
    relativeCotangentPresheaf_basicOpenEquiv S f hU r (a ⊗ₜ[Γ(X, U)] w) =
      a • (show (relativeCotangentPresheaf S f).obj (op (X.basicOpen r)) from
        (relativeCotangentPresheaf S f).map (homOfLE (X.basicOpen_le r)).op w) := by
  let N := (relativeCotangentPresheaf S f).obj (op (X.basicOpen r))
  let : Module Γ(X, U) N := Module.compHom N (algebraMap Γ(X, U) Γ(X, X.basicOpen r))
  let : IsScalarTower Γ(X, U) Γ(X, X.basicOpen r) N :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  unfold relativeCotangentPresheaf_basicOpenEquiv
  apply IsBaseChange.equiv_tmul

variable (A : CommRingCat.{u}) [Algebra S A]

local notation "XA" => (Spec A)
local notation "fSA" => Spec.algebraMap S A

set_option backward.isDefEq.respectTransparency false in
private theorem affineBaseSections_spec_app (U : (XA).Opens) :
    (affineBaseSections S fSA).app (op U) =
      CommRingCat.ofHom (algebraMap S A) ≫ CommRingCat.ofHom (algebraMap A Γ(XA, U)) := by
  let g : CommRingCat.of S ⟶ A := CommRingCat.ofHom (algebraMap S A)
  change (Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ (Spec.map g).appTop ≫
    (XA).presheaf.map U.leTop.op = _
  rw [IsAffineOpen.algebraMap_Spec_obj]
  change _ = g ≫
    (Scheme.ΓSpecIso A).inv ≫ (XA).presheaf.map U.leTop.op
  rw [← Category.assoc g, Scheme.ΓSpecIso_inv_naturality g, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient algebra's universal differentials restrict to the
relative differentials on any open of its spectrum. -/
def relativeCotangentSpecToOpen (U : (XA).Opens) :
    CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap S A)) ⟶
      (ModuleCat.restrictScalars (algebraMap A Γ(XA, U))).obj
        ((relativeCotangentPresheaf S fSA).obj (op U)) :=
  CommRingCat.KaehlerDifferential.map (g := 𝟙 (CommRingCat.of S))
    (g' := CommRingCat.ofHom (algebraMap A Γ(XA, U)))
    (by rw [Category.id_comp, affineBaseSections_spec_app S A U])

@[simp]
theorem relativeCotangentSpecToOpen_d (U : (XA).Opens) (a : A) :
    relativeCotangentSpecToOpen S A U (CommRingCat.KaehlerDifferential.d a) =
      CommRingCat.KaehlerDifferential.d (algebraMap A Γ(XA, U) a) :=
  CommRingCat.KaehlerDifferential.map_d _ a

set_option backward.isDefEq.respectTransparency false in
/-- For a principal open in the spectrum of an actual algebra `A`, the map
from `Ω[A/S]` to its relative cotangent sections is a localization. -/
theorem relativeCotangentSpecToOpen_isLocalizedModule (a : A) :
    IsLocalizedModule.Away a
      (relativeCotangentSpecToOpen S A (PrimeSpectrum.basicOpen a)).hom := by
  let U : (XA).Opens := PrimeSpectrum.basicOpen a
  let B := Γ(XA, U)
  let b := ((affineBaseSections S fSA).app (op U)).hom
  let hAlgebra : Algebra A B := inferInstanceAs (Algebra A Γ(XA, U))
  let : Algebra A B := hAlgebra
  have hLoc : @IsLocalization.Away A _ a B _ hAlgebra :=
    inferInstanceAs (IsLocalization.Away a Γ(XA, (PrimeSpectrum.basicOpen a : (XA).Opens)))
  let : Algebra S A := (algebraMap S A).toAlgebra
  let : Algebra S B := b.toAlgebra
  let hAlgebra' := (algebraMap A B).toAlgebra
  have hAlgebra_eq : hAlgebra' = hAlgebra := @toAlgebra_algebraMap A B _ _ hAlgebra
  have hLoc' : @IsLocalization.Away A _ a B _ hAlgebra' :=
    (congrArg (fun alg ↦ @IsLocalization.Away A _ a B _ alg) hAlgebra_eq).mpr hLoc
  let : Algebra A B := hAlgebra'
  let : IsLocalization.Away a B := hLoc'
  have halg : b = (algebraMap A B).comp (algebraMap S A) :=
    congrArg CommRingCat.Hom.hom (affineBaseSections_spec_app S A U)
  let : IsScalarTower S A B := IsScalarTower.of_algebraMap_eq' halg
  exact KaehlerDifferential.isLocalizedModule_map S A B (Submonoid.powers a)

set_option backward.isDefEq.respectTransparency false in
/-- On the full affine scheme the universal differential restriction is
bijective. This is localization at the powers of `1`. -/
theorem relativeCotangentSpecToOpen_bijective_top :
    Function.Bijective (relativeCotangentSpecToOpen S A ⊤).hom := by
  let g := (relativeCotangentSpecToOpen S A ⊤).hom
  have hg := relativeCotangentSpecToOpen_isLocalizedModule S A (1 : A)
  change IsLocalizedModule (Submonoid.powers (1 : A))
    (relativeCotangentSpecToOpen S A (PrimeSpectrum.basicOpen (1 : A))).hom at hg
  rw [PrimeSpectrum.basicOpen_one, Submonoid.powers_one] at hg
  let : IsLocalizedModule (⊥ : Submonoid A) g := hg
  constructor
  · intro x y hxy
    obtain ⟨u, hu⟩ := IsLocalizedModule.exists_of_eq (S := (⊥ : Submonoid A)) (f := g) hxy
    have h₁ : (u : A) = 1 := u.property
    simpa only [Submonoid.smul_def, h₁, one_smul] using hu
  · intro y
    obtain ⟨⟨x, u⟩, hx⟩ := IsLocalizedModule.surj (⊥ : Submonoid A) g y
    have h₁ : (u : A) = 1 := u.property
    have hxy : y = g x := by simpa only [Submonoid.smul_def, h₁, one_smul] using hx
    exact ⟨x, hxy.symm⟩

end QtSelection.Geometry.Canonical
