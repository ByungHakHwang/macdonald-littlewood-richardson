import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffine
import QtSelection.Geometry.Canonical.IdealSheafSectionQuotient

/-!
# Quotient maps of embedded universal families on affine opens
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane)

universe u

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {l m : ℕ}
  (f : X ⟶ hilbertScheme S l) (g : X ⟶ hilbertScheme S m)
  (hfg : hilbertUniversalFamilyIdeal S a g ≤ hilbertUniversalFamilyIdeal S a f)

local notation "I" => hilbertUniversalFamilyIdeal S a g
local notation "J" => hilbertUniversalFamilyIdeal S a f
local notation "π" => pullback.fst a (Spec.algebraMap S (Plane (R := S)))
local notation "πf" => hilbertUniversalFamilyToBase S a f
local notation "πg" => hilbertUniversalFamilyToBase S a g

/-- The restriction from the larger embedded family's sections to the smaller one. -/
def hilbertUniversalFamilyContainmentRestriction (V : X.Opens) :
    Γ(hilbertUniversalFamilyScheme S a g, (πg) ⁻¹ᵁ V) ⟶
      Γ(hilbertUniversalFamilyScheme S a f, (πf) ⁻¹ᵁ V) :=
  (Scheme.IdealSheafData.inclusion hfg).appLE _ _ (by
    change ((J).subschemeι ≫ (π)) ⁻¹ᵁ V ≤
      (Scheme.IdealSheafData.inclusion hfg) ⁻¹ᵁ ((I).subschemeι ≫ (π)) ⁻¹ᵁ V
    rw [← Scheme.IdealSheafData.inclusion_subschemeι_assoc hfg]
    rfl)

variable {R : Type u} [CommRing R] [Algebra S R] (j : Spec (CommRingCat.of R) ⟶ X)
  [IsOpenImmersion j] (h : j ≫ a = Spec.algebraMap S R)

local notation "U" => hilbertPlaneAffineOpen S a j h
local notation "V" => Scheme.Hom.opensRange j
local notation "p" => hilbertUniversalFamilyAffinePullback S a j h
local notation "coord" => hilbertPlaneAffineCoordinateIso S a j h
local notation "e" => hilbertUniversalFamilyAffineSectionIso S a j h

include hfg h in
/-- The two classifying ideals on an affine chart inherit the global inclusion. -/
theorem hilbertUniversalFamilyAffineContainment_le :
    (familyOfAffineHilbertPoint S m (j ≫ g)).ideal ≤ (familyOfAffineHilbertPoint S l (j ≫ f)).ideal := by
  have hi : (I).ideal (U) ≤ (J).ideal (U) := hfg (U)
  have he := Ideal.map_mono (f := (coord).hom.hom) hi
  rwa [hilbertUniversalFamilyIdeal_affineChart S a j h g,
    hilbertUniversalFamilyIdeal_affineChart S a j h f] at he

/-- The restriction between the two section algebras becomes the ordinary
factor map in polynomial coordinates. -/
theorem hilbertUniversalFamilyAffineContainmentRestriction_apply
    (hI : (familyOfAffineHilbertPoint S m (j ≫ g)).ideal ≤
      (familyOfAffineHilbertPoint S l (j ≫ f)).ideal)
    (z : Γ(hilbertUniversalFamilyScheme S a g, (πg) ⁻¹ᵁ (V))) :
    (e f).hom (hilbertUniversalFamilyContainmentRestriction S a f g hfg (V) z) =
      Ideal.Quotient.factorₐ R hI ((e g).hom z) := by
  obtain ⟨r, rfl⟩ := hilbertUniversalFamilyAffinePullback_surjective S a j h g z
  have eq₁ : hilbertUniversalFamilyContainmentRestriction S a f g hfg (V) (p g r) = p f r :=
    congrArg (fun q ↦ q r) (Canonical.idealSubschemeInclusion_appLE (π) hfg (V) (U).1
      (hilbertPlaneAffineChart_opensRange S a j h))
  have eq₂ : (e f).hom (p f r) =
      Ideal.Quotient.mk (familyOfAffineHilbertPoint S l (j ≫ f)).ideal ((coord).hom r) :=
    congrArg (fun q ↦ q r) (hilbertUniversalFamilyAffineSectionIso_pullback S a j h f)
  have eq₃ : (e g).hom (p g r) =
      Ideal.Quotient.mk (familyOfAffineHilbertPoint S m (j ≫ g)).ideal ((coord).hom r) :=
    congrArg (fun q ↦ q r) (hilbertUniversalFamilyAffineSectionIso_pullback S a j h g)
  rw [eq₁, eq₂, eq₃]
  exact (Ideal.Quotient.factorₐ_apply_mk _ _ _).symm

end QtSelection.Geometry.MonomialChart.Atlas
