import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyResidual
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyResidualCoefficient

/-!
# The residual affine section comparison commutes with restriction
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane)

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "M" => hilbertUniversalResidualModule S a f g hfg
local notation "ι" => kernel.ι (hilbertTautologicalModuleRestriction S a f g hfg)
local notation "φ" => IsScalarTower.toAlgHom S R T
local notation "U" => Scheme.Hom.opensRange j
local notation "V" => Scheme.Hom.opensRange k
local notation "i" => Quiver.Hom.op (homOfLE (affineSpecOpen_le_of_factor j k
  (CommRingCat.ofHom (AlgHom.toRingHom (φ))) h))
local notation "incR" => hilbertUniversalFamilyAffineContainment_le S a f g hfg j hj
local notation "incT" => hilbertUniversalFamilyAffineContainment_le S a f g hfg k hk
local notation "E" => hilbertUniversalResidualModuleAffineIso S a f g hfg j hj (incR)
local notation "E'" => hilbertUniversalResidualModuleAffineIso S a f g hfg k hk (incT)
set_option hygiene true

variable (S : Type u) [CommRing S] {X : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of S))
  {n m : ℕ} (f : X ⟶ hilbertScheme S n) (g : X ⟶ hilbertScheme S m)
  (hfg : hilbertUniversalFamilyIdeal S a g ≤ hilbertUniversalFamilyIdeal S a f)
  {R T : Type u} [CommRing R] [CommRing T] [Algebra S R] [Algebra S T] [Algebra R T]
  [IsScalarTower S R T]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)
  (k : Spec (CommRingCat.of T) ⟶ X) [IsOpenImmersion k] (hk : k ≫ a = Spec.algebraMap S T)
  (h : k = Spec.algebraMap R T ≫ j)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the actual residual section to a smaller affine open is
extension of coefficients between the two classified quotient kernels. -/
theorem hilbertUniversalResidualModuleAffineIso_restrict (z : Γ(M, U)) :
    (E').hom ((M).presheaf.map (i) z) =
      hilbertUniversalResidualCoefficient S f g j k h (incR) (incT) ((E).hom z) := by
  let u : Plane (R := R) ⧸ (familyOfAffineHilbertPoint S m (j ≫ g)).ideal := ((E).hom z).val
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective u
  have hcoe : (hilbertUniversalResidualCoefficient S f g j k h (incR) (incT) ((E).hom z)).val =
      Ideal.Quotient.mk (familyOfAffineHilbertPoint S m (k ≫ g)).ideal
        (MvPolynomial.map (algebraMap R T) p) :=
    AffineFamily.containmentKernelCoefficientMapOfEq_val_mk _ _ _ _ ((E).hom z) p hp.symm
  apply Subtype.ext
  rw [hcoe, hilbertUniversalResidualModuleAffineIso_hom_val S a f g hfg k hk (incT)]
  let e := (ι : M ⟶ hilbertTautologicalModule S a g).mapPresheaf
  have hn := congrArg (fun t ↦ t z) (e.naturality (i))
  change (ι).app (V) ((M).presheaf.map (i) z) = _ at hn
  rw [hn]
  let Z := hilbertUniversalFamilyScheme S a g
  let π := hilbertUniversalFamilyToBase S a g
  let v : Γ(Z, π ⁻¹ᵁ (U)) := (ι).app (U) z
  change (hilbertUniversalFamilyAffineSectionIso S a k hk g).hom
    (Z.presheaf.map (homOfLE (hilbertUniversalFamilyAffineOpen_le S a j k (φ) h g)).op v) = _
  rw [hilbertUniversalFamilyAffineSectionIso_restrict_apply S a j hj k hk (φ) h g]
  have hval : (hilbertUniversalFamilyAffineSectionIso S a j hj g).hom v = u :=
    (hilbertUniversalResidualModuleAffineIso_hom_val S a f g hfg j hj (incR) z).symm
  rw [hval]
  rw [← hp, hilbertUniversalFamilyAffineQuotientMap_mk]
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
