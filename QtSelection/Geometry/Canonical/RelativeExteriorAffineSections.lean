import QtSelection.Geometry.Canonical.AffineSheafificationEvaluation
import QtSelection.Geometry.Canonical.RelativeExteriorCotangentPullback

/-!
# Native exterior differential sections on affine opens

The sheafification unit is invertible on an affine open. It identifies
the actual algebraic exterior powers of its section ring differentials
with the sections of the exterior cotangent sheaf.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

private theorem specPresheafSheafificationUnit_top_bijective {A : CommRingCat.{u}}
    (P : (Spec A).PresheafOfModules)
    (h : ∀ r : A, IsLocalizedModule.Away r (specPresheafBasicOpenRestriction P r)) :
    Function.Bijective ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec A))
      P.presheaf).app (op ⊤)) := by
  let W : (Spec A).Opens := ⊤
  let T := (specPresheafInModuleCat P).obj (op W)
  let e := specPresheafSheafificationIsoTilde P h
  let η := (CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec A)) P.presheaf).app (op W)
  let F := Scheme.Modules.toPresheaf (Spec A) ⋙ (CategoryTheory.evaluation _ Ab).obj (op W)
  let e₀ := F.mapIso e
  have hComp : (fun z : P.obj (op W) ↦ e₀.hom (η z)) =
      (fun z : P.obj (op W) ↦ tilde.toOpen T W z) := by
    funext z
    have hz := specPresheafSheafificationIsoTilde_open_restriction P h W (show T from z)
    rw [show (homOfLE (le_top : W ≤ ⊤)).op = 𝟙 (op W) from Subsingleton.elim _ _, P.map_id] at hz
    exact hz
  apply (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso e₀.hom) η).mp
  exact (congrArg (fun k : P.obj (op W) → _ ↦ Function.Bijective k) hComp).mpr
    (ConcreteCategory.bijective_of_isIso (tilde.toOpen T ⊤))

private theorem relativeExteriorCotangentSheafificationUnit_spec_top_bijective
    (K : Type u) [CommRing K] {A : CommRingCat.{u}} (f : Spec A ⟶ Spec (CommRingCat.of K))
    (n : ℕ) :
    Function.Bijective ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec A))
      (relativeExteriorCotangentPresheaf K f n).presheaf).app (op ⊤)) := by
  obtain ⟨g, rfl : Spec.map g = f⟩ := Spec.homEquiv.symm.surjective f
  let _ : Algebra K A := g.hom.toAlgebra
  exact specPresheafSheafificationUnit_top_bijective _ (relativeExteriorCotangentSpec_isLocalizedModule K A n)

variable (K : Type u) [CommRing K] {Y : Scheme.{u}}
  (f : Y ⟶ Spec (CommRingCat.of K)) (n : ℕ)

local notation "P" => relativeExteriorCotangentPresheaf K f n
local notation "M" => relativeExteriorCotangentSheaf K f n
local notation "η" => CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (P).presheaf
local notation "ηₘ" => (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P

/-- Sheafification leaves the sectionwise exterior differential module
unchanged on every affine open. -/
theorem relativeExteriorCotangentSheafificationUnit_bijective {U : Y.Opens} (hU : IsAffineOpen U) :
    Function.Bijective ((η).app (op U)) := by
  let X := Spec Γ(Y, U)
  let j := hU.fromSpec
  let V : X.Opens := ⊤
  have hImage : j ''ᵁ V = U := j.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  suffices h : Function.Bijective ((η).app (op (j ''ᵁ V))) by
    exact (congrArg (fun W : Y.Opens ↦ Function.Bijective ((η).app (op W))) hImage).mp h
  let Q := relativeExteriorCotangentPresheaf K (j ≫ f) n
  let ηX := (CategoryTheory.toSheafify (Opens.grothendieckTopology X) Q.presheaf).app (op V)
  let e := relativeExteriorCotangentPresheafRestrictIso K j f n
  let b := relativeExteriorCotangentSheafRestrictIso K j f n
  let F := PresheafOfModules.toPresheaf X.ringCatSheaf.obj ⋙ (CategoryTheory.evaluation _ Ab).obj (op V)
  let G := Scheme.Modules.toPresheaf X ⋙ (CategoryTheory.evaluation _ Ab).obj (op V)
  let e₀ := F.mapIso e
  let b₀ := G.mapIso b
  have hComp : (fun z : Q.obj (op V) ↦ (η).app (op (j ''ᵁ V)) (e₀.hom z)) =
      (fun z : Q.obj (op V) ↦ b₀.hom (ηX z)) := by
    funext z
    exact congr($(relativeExteriorCotangentSheafRestrictIso_hom_toSheafify K j f n).app (op V) z).symm
  apply (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso e₀.hom)).mp
  exact (congrArg (fun k : Q.obj (op V) → _ ↦ Function.Bijective k) hComp).mpr
    ((ConcreteCategory.bijective_of_isIso b₀.hom).comp
      (relativeExteriorCotangentSheafificationUnit_spec_top_bijective K (j ≫ f) n))

/-- Native exterior forms over the actual affine section ring are
the sections of its exterior cotangent sheaf. -/
def relativeExteriorCotangentSectionsEquiv {U : Y.Opens} (hU : IsAffineOpen U) :
    letI : Algebra K Γ(Y, U) := ((affineBaseSections K f).app (op U)).hom.toAlgebra
    (⋀[Γ(Y, U)]^n (KaehlerDifferential K Γ(Y, U))) ≃ₗ[Γ(Y, U)] Γ(M, U) :=
  LinearEquiv.ofBijective ((ηₘ).app (op U)).hom
    (relativeExteriorCotangentSheafificationUnit_bijective K f n hU)

/-- The native affine section equivalence is the sheafification unit. -/
theorem relativeExteriorCotangentSectionsEquiv_apply {U : Y.Opens} (hU : IsAffineOpen U)
    (z : (P).obj (op U)) :
    relativeExteriorCotangentSectionsEquiv K f n hU z = (η).app (op U) z := rfl

end QtSelection.Geometry.Canonical
