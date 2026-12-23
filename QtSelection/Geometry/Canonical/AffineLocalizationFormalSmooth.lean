import QtSelection.Geometry.Canonical.LocalizationAffineOpenSections
import QtSelection.Geometry.Canonical.RelativeExteriorCotangentPullback
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Formal smoothness of the actual affine section algebras after localization

The coefficient-localization comparison and principal restriction are
localizations on sections. Composing their native ring maps with the
original smooth structural map gives formally smooth section algebras.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

section Opens

variable (K : Type u) [CommRing K] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of K)) {U : X.Opens} (hU : IsAffineOpen U)

include hU

/-- For a smooth morphism to an affine spectrum, the structural section
map on each affine open is the actual smooth coordinate ring map. -/
theorem affineBaseSections_smooth_of_smooth [Smooth f] :
    ((affineBaseSections K f).app (op U)).hom.Smooth := by
  let e : U ≤ f ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of K)).Opens) := by simp
  let a := (Scheme.ΓSpecIso (CommRingCat.of K)).inv
  let b := f.appLE ⊤ U e
  change (b.hom.comp a.hom).Smooth
  exact (RingHom.Smooth.respectsIso.cancel_left_isIso a b).mpr
    (f.smooth_appLE (isAffineOpen_top _) hU e)

/-- The structural section map remains formally smooth on a principal
refinement of an affine open. -/
theorem affineBaseSections_formallySmooth_basicOpen (r : Γ(X, U))
    (h : ((affineBaseSections K f).app (op U)).hom.FormallySmooth) :
    ((affineBaseSections K f).app (op (X.basicOpen r))).hom.FormallySmooth := by
  let l : op U ⟶ op (X.basicOpen r) := (homOfLE (X.basicOpen_le r)).op
  let a := (affineBaseSections K f).app (op U)
  let b := X.presheaf.map l
  let _ : IsLocalization.Away r Γ(X, X.basicOpen r) := hU.isLocalization_basicOpen r
  have hb : b.hom.FormallySmooth := by
    change (algebraMap Γ(X, U) Γ(X, X.basicOpen r)).FormallySmooth
    exact RingHom.formallySmooth_algebraMap.mpr (Algebra.FormallySmooth.of_isLocalization (.powers r))
  have he : (affineBaseSections K f).app (op (X.basicOpen r)) = a ≫ b := by
    have hn := (affineBaseSections K f).naturality l
    rw [Functor.const_obj_map] at hn
    exact (Category.id_comp ((affineBaseSections K f).app (op (X.basicOpen r)))).symm.trans hn
  exact (congrArg (fun g ↦ g.hom.FormallySmooth) he).mpr (h.comp hb)

end Opens

section Coefficients

variable {A K : Type u} [CommRing A] [CommRing K] {X : Scheme.{u}}
  (π : X ⟶ Spec (CommRingCat.of A)) (M : Submonoid A)
  (f : X ⟶ Spec (CommRingCat.of K)) {U : X.Opens} (hU : IsAffineOpen U)

include hU

local notation "g" => Spec.algebraMap A (Localization M)
local notation "Y" => pullback g π
local notation "j" => pullback.snd g π
local notation "V" => (j) ⁻¹ᵁ U

/-- Formal smoothness over the original base persists on the inverse
image of an affine open under any coefficient localization. -/
theorem pullbackLocalization_affineBaseSections_formallySmooth
    (h : ((affineBaseSections K f).app (op U)).hom.FormallySmooth) :
    ((affineBaseSections K ((j) ≫ f)).app (op V)).hom.FormallySmooth := by
  let R := Γ(X, U)
  let S := Γ(Y, V)
  let b := (j).app U
  let T := M.map ((affineBaseSections A π).app (op U)).hom
  let _ : Algebra R S := b.hom.toAlgebra
  let _ : IsLocalization T S := pullbackLocalization_app_isLocalization π M U hU
  have hb : b.hom.FormallySmooth :=
    RingHom.formallySmooth_algebraMap.mpr (Algebra.FormallySmooth.of_isLocalization T)
  exact (congrArg (fun m ↦ m.hom.FormallySmooth) (affineBaseSections_comp_schemeApp K (j) f U)).mpr
    (h.comp hb)

/-- The actual affine section algebras of a coefficient localization of a
smooth scheme are formally smooth over the original base. -/
theorem pullbackLocalization_affineBaseSections_formallySmooth_of_smooth [Smooth f] :
    ((affineBaseSections K ((j) ≫ f)).app (op V)).hom.FormallySmooth :=
  pullbackLocalization_affineBaseSections_formallySmooth π M f hU
    (affineBaseSections_smooth_of_smooth K f hU).formallySmooth

end Coefficients

end QtSelection.Geometry.Canonical
