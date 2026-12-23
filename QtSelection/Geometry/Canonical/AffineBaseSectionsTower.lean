import QtSelection.Geometry.Canonical.RelativeCotangent

/-!
# Structural algebras for a tower of affine bases
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

variable (K R : Type u) [CommRing K] [CommRing R] [Algebra K R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- Passing to the smaller affine base composes the scalar homomorphisms
on all open section rings. -/
theorem affineBaseSections_comp_algebraMap (U : X.Opensᵒᵖ) :
    (affineBaseSections K (f ≫ Spec.algebraMap K R)).app U =
      CommRingCat.ofHom (algebraMap K R) ≫ (affineBaseSections R f).app U := by
  let a : CommRingCat.of K ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap K R)
  change (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (f ≫ Spec.map a).appTop ≫ _ =
    a ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop ≫ _
  simp only [Scheme.Hom.comp_appTop, Category.assoc]
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc a]

end QtSelection.Geometry.Canonical
