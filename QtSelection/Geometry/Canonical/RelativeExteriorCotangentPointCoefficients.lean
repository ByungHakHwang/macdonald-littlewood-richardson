import QtSelection.Geometry.Canonical.RelativeExteriorCotangentStalk
import QtSelection.Algebra.SplitComplexBaseChange

/-!
# Native exterior germs in exterior coefficient coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (κ : Type u) [CommRing κ] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of κ)) (x : X) {U : X.Opens} (hx : x ∈ U)

local notation "SecRing" => Γ(X, U)
local notation "StalkRing" => X.presheaf.stalk x
local notation "α" => ((affineBaseSections κ f).app (op U)).hom.toAlgebra
local notation "β" => affineBaseStalkAlgebra κ f x
local notation "γ" => (X.presheaf.germ U x hx).hom.toAlgebra

/-- The literal exterior germ is the exterior coefficient map of the
native differential map along the section-ring germ. -/
theorem relativeExteriorCotangentStalkGerm_eq_exteriorCoefficientMap (s : ℕ) :
    letI : Algebra κ SecRing := α
    letI : Algebra κ StalkRing := β
    letI : Algebra SecRing StalkRing := γ
    letI : IsScalarTower κ SecRing StalkRing := isScalarTower_affineBaseSections_stalk κ f x U hx
    ∀ z : (relativeExteriorCotangentPresheaf κ f s).obj (op U),
      relativeExteriorCotangentStalkGerm κ f x s U hx z =
        exteriorCoefficientMap (A := StalkRing) s (KaehlerDifferential.map κ κ SecRing StalkRing) z := by
  let _ : Algebra κ SecRing := α
  let _ : Algebra κ StalkRing := β
  let _ : Algebra SecRing StalkRing := γ
  let _ : IsScalarTower κ SecRing StalkRing := isScalarTower_affineBaseSections_stalk κ f x U hx
  let l := relativeCotangentStalkGerm κ f x U hx
  let d := KaehlerDifferential.map κ κ SecRing StalkRing
  let L := ⋀[StalkRing]^s Ω[StalkRing⁄κ]
  let _ : Module SecRing L := Module.compHom _ (algebraMap SecRing StalkRing)
  let _ : IsScalarTower SecRing StalkRing L := IsScalarTower.of_compHom _ _ _
  let g := exteriorCoefficientMap (A := StalkRing) s d
  let h := relativeExteriorCotangentStalkGerm κ f x s U hx
  have e : h.hom = g := by
    apply exteriorPower.linearMap_ext (R := SecRing)
    apply AlternatingMap.ext
    intro z
    change exteriorModuleRestrict (X.presheaf.germ U x hx) l s (ModuleCat.exteriorPower.mk z) =
      exteriorCoefficientMap (A := StalkRing) s d (exteriorPower.ιMulti SecRing s z)
    rw [exteriorModuleRestrict_mk, exteriorCoefficientMap_ιMulti]
    rfl
  intro z
  exact LinearMap.congr_fun e z

end QtSelection.Geometry.Canonical
