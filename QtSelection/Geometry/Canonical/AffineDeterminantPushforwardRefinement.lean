import QtSelection.Geometry.Canonical.AffineDeterminantOpenRestriction
import QtSelection.Geometry.Cohomology.OpenImmersionPushforwardBaseChange

/-!
# The direct image of the determinant on a smaller affine chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

open Cohomology

universe u

set_option quotPrecheck false
set_option maxRecDepth 3500

set_option hygiene false
local notation "X'" => Spec (CommRingCat.of T)
local notation "Y'" => Spec (CommRingCat.of B)
local notation "b" => Spec.algebraMap R A
local notation "b'" => Spec.algebraMap T B
local notation "j" => Spec.algebraMap R T
local notation "q" => Spec.algebraMap A B
local notation "P" => (Scheme.Modules.pullback (b)).obj (tilde H)
local notation "G" => (Scheme.Modules.pushforward (b)).obj (P)
local notation "M" => ModuleCat.of A (A ⊗[R] H)
local notation "N" => ModuleCat.of B (B ⊗[T] H')
local notation "N₀" => (ModuleCat.restrictScalars (algebraMap T B)).obj (N)
local notation "l" => affineDeterminantTensorCoefficientEquiv R A T B H H' d
local notation "U" => j ''ᵁ (⊤ : (X').Opens)
local notation "V" => b ⁻¹ᵁ (U)
local notation "W" => q ''ᵁ (⊤ : (Y').Opens)
set_option hygiene true

variable (R A T B : Type u) [CommRing R] [CommRing A] [CommRing T] [CommRing B]
  [Algebra R A] [Algebra R T] [Algebra A B] [Algebra T B] [Algebra R B]
  [IsScalarTower R A B] [IsScalarTower R T B]
  (H : ModuleCat.{u} R) (H' : ModuleCat.{u} T) (d : T ⊗[R] H ≃ₗ[T] H')

variable [IsOpenImmersion (Spec.algebraMap R T)] [IsOpenImmersion (Spec.algebraMap A B)]

/-- Restriction of the affine determinant direct image is the associated
scalar-extended determinant module over the smaller affine base. -/
def affineDeterminantPushforwardRefinementIso
    (hc : (q) ≫ (b) = (b') ≫ (j)) (hr : (q).opensRange = (b) ⁻¹ᵁ (j).opensRange) :
    (G).restrict (j) ≅ tilde (N₀) := by
  let Q := Scheme.Modules.pushforward (b')
  let r : (G).restrict (j) ≅ Q.obj ((P).restrict (q)) :=
    (pushforwardRestrictIsoOfOpenSquare (b) (b') (j) (q) hc hr).app (P)
  let p : (P).restrict (q) ≅ tilde (N) :=
    affineDeterminantPullbackOpenRestrictionIso R A T B H H' d
  let e : Q.obj (tilde (N)) ≅ tilde (N₀) :=
    tildePushforwardAffineIso (CommRingCat.ofHom (algebraMap T B)) (N)
  exact r ≪≫ Q.mapIso p ≪≫ e

/-- On the top of the smaller base chart, the direct image comparison
reads the same determinant generator with its extended coefficients. -/
theorem affineDeterminantPushforwardRefinementIso_hom_top_native
    (hc : (q) ≫ (b) = (b') ≫ (j)) (hr : (q).opensRange = (b) ⁻¹ᵁ (j).opensRange)
    (z : M) :
    let z₀ : (N) := (l) ((1 : B) ⊗ₜ[A] z)
    (affineDeterminantPushforwardRefinementIso R A T B H H' d hc hr).hom.app ⊤
      (affineDeterminantPullbackGenerator R A H (U) z) =
    tilde.toOpen (R := CommRingCat.of T) (N₀) ⊤ (show N₀ from z₀) := by
  intro z₀
  let a := affineDeterminantPullbackTildeIso R A H
  let p := (pushforwardRestrictIsoOfOpenSquare (b) (b') (j) (q) hc hr).app (P)
  let r := affineDeterminantPullbackOpenRestrictionIso R A T B H H' d
  let t := tildePushforwardAffineIso (CommRingCat.ofHom (algebraMap T B)) (N)
  let x := tilde.toOpen (R := CommRingCat.of A) (M) (V) z
  let y := a.inv.app (V) x
  let w := a.inv.app (W) (tilde.toOpen (R := CommRingCat.of A) (M) (W) z)
  let z₁ : (N₀) := z₀
  let h := openSquare_image_preimage_eq (b) (b') (j) (q) hc hr (⊤ : (X').Opens)
  let i := (eqToHom h).op
  have hp : p.hom.app ⊤ y = (P).val.map i y :=
    pushforwardRestrictIsoOfOpenSquare_hom_app_app (b) (b') (j) (q) hc hr (P) ⊤ y
  have hx : (P).val.map i y = w := by
    have hn := PresheafOfModules.naturality_apply a.inv.val i x
    have ht := congr($(tilde.toOpen_res (M) (V) (W) i.unop) z)
    exact hn.symm.trans (congrArg (a.inv.app (W)) ht)
  have hw : r.hom.app ⊤ w = tilde.toOpen (R := CommRingCat.of B) (N) ⊤ z₀ :=
    affineDeterminantPullbackOpenRestrictionIso_hom_top_native R A T B H H' d z
  let u := tilde.toOpen (R := CommRingCat.of T) (N₀) ⊤ z₁
  have hz : t.inv.app ⊤ u = tilde.toOpen (R := CommRingCat.of B) (N) ⊤ z₀ :=
    tildePushforwardAffineIso_inv_toOpen (CommRingCat.ofHom (algebraMap T B)) (N) ⊤ z₁
  have ht : t.hom.app ⊤ (tilde.toOpen (R := CommRingCat.of B) (N) ⊤ z₀) =
      u :=
    (congrArg (t.hom.app ⊤) hz).symm.trans (congr($(t.inv_hom_id).app ⊤ u))
  change t.hom.app ⊤ (r.hom.app ⊤ (p.hom.app ⊤ y)) = u
  exact (congrArg (t.hom.app ⊤) ((congrArg (r.hom.app ⊤) (hp.trans hx)).trans hw)).trans ht

end QtSelection.Geometry.Canonical
