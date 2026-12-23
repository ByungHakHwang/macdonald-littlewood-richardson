import QtSelection.Geometry.MonomialChart.Atlas.AffineChartSectionScalars

/-!
# The coordinates of a spectrum parametrized by its section ring
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


private theorem fromSpec_transport {X : Scheme.{u}} {U V : X.Opens}
    (h : U = V) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    Spec.map (X.presheaf.map (eqToHom h).op) ≫ hV.fromSpec = hU.fromSpec := by
  subst V
  rw [eqToHom_refl, op_id]
  have hi := X.presheaf.map_id (op U)
  change X.presheaf.map (𝟙 (op U)) = 𝟙 _ at hi
  rw [hi, Spec.map_id, Category.id_comp]

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {R : Type u} [CommRing R]
  (e : Γ(X, U) ≅ CommRingCat.of R)

local notation "j" => Spec.map e.hom ≫ hU.fromSpec

/-- Parametrizing an affine open by an isomorphic coordinate algebra
gives exactly that isomorphism on its actual section ring. -/
theorem affineSpecOpenCoordinateIso_parametrization :
    let h : (j).opensRange = U := by
      rw [Scheme.Hom.opensRange_comp_of_isIso, IsAffineOpen.opensRange_fromSpec]
    X.presheaf.map (eqToHom h).op ≫ (affineSpecOpenCoordinateIso (j)).hom = e.hom := by
  dsimp only
  let h : (j).opensRange = U := (Scheme.Hom.opensRange_comp_of_isIso ..).trans hU.opensRange_fromSpec
  let hJ := isAffineOpen_opensRange (j)
  change X.presheaf.map (eqToHom h).op ≫ (affineSpecOpenCoordinateIso (j)).hom = _
  apply Spec.map_injective
  apply (cancel_mono hU.fromSpec).mp
  rw [Spec.map_comp, Category.assoc, fromSpec_transport h hJ hU, affineSpecOpenCoordinateIso_Spec_map]

end QtSelection.Geometry.MonomialChart.Atlas
