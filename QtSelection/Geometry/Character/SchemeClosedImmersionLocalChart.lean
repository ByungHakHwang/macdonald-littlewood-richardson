import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Affine charts of a closed immersion over a ring

An affine open of the ambient scheme and its inverse image are related
by the original closed immersion, represented by a surjective algebra map.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry

set_option backward.isDefEq.respectTransparency false in
/-- The actual closed immersion over an affine base is represented around
each source point by a surjective map of affine coordinate algebras. -/
theorem exists_closedImmersion_affineChart {K : Type u} [CommRing K]
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsClosedImmersion j]
    (π : Y ⟶ Spec (CommRingCat.of K)) (x : X) :
    ∃ (A B : CommRingCat.{u}) (aK : Algebra K A) (bK : Algebra K B)
      (a : Spec A ⟶ Y) (b : Spec B ⟶ X),
      letI := aK
      letI := bK
      ∃ f : A →ₐ[K] B, ∃ y : PrimeSpectrum B,
        IsOpenImmersion a ∧ IsOpenImmersion b ∧ b y = x ∧ Function.Surjective f ∧
          Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a = b ≫ j ∧
          a ≫ π = Spec.algebraMap K A ∧
          b ≫ j ≫ π = Spec.algebraMap K B := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (j x)) isOpen_univ
  let V := j ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage j
  let A := Γ(Y, U)
  let B := Γ(X, V)
  let a := hU.fromSpec
  let b := hV.fromSpec
  let r : A ⟶ B := j.app U
  have hr : Spec.map r ≫ a = b ≫ j := by
    change Spec.map (j.app U) ≫ a = b ≫ j
    rw [j.app_eq_appLE]
    exact hU.SpecMap_appLE_fromSpec j hV le_rfl
  let πA := a ≫ π
  let πB := b ≫ j ≫ π
  have hπ : Spec.map r ≫ πA = πB := by
    change Spec.map r ≫ (a ≫ π) = b ≫ j ≫ π
    rw [← Category.assoc, hr, Category.assoc]
  let aK : Algebra K A := (Spec.preimage πA).hom.toAlgebra
  let bK : Algebra K B := (Spec.preimage πB).hom.toAlgebra
  let f : A →ₐ[K] B := {
    __ := r.hom
    commutes' k := by
      change r.hom ((Spec.preimage πA).hom k) = (Spec.preimage πB).hom k
      rw [← hπ, Spec.preimage_comp, Spec.preimage_map]
      rfl }
  obtain ⟨y, hy⟩ : x ∈ Set.range b := by
    rw [hV.range_fromSpec]
    exact hxU
  exact ⟨A, B, aK, bK, a, b, f, y, inferInstance, inferInstance, hy,
    j.app_surjective U hU, hr, (Spec.map_preimage πA).symm, (Spec.map_preimage πB).symm⟩

end QtSelection.Geometry
