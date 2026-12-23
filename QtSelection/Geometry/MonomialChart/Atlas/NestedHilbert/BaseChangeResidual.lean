import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.BaseChange

/-!
# Base change of the residual point

Changing the coefficient algebra preserves the scalar support of the
difference line in a nested flag of adjacent lengths.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open MvPolynomial

universe u


variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] (n : ℕ)

local notation "N₁" => nestedHilbertScheme T n (n + 1)
local notation "p₀" => nestedHilbertToBase S n (n + 1)
local notation "p₁" => nestedHilbertToBase T n (n + 1)
local notation "I₀" => nestedHilbertInclusion S n (n + 1)
local notation "I₁" => nestedHilbertInclusion T n (n + 1)
local notation "π" => nestedHilbertCoefficientMap S T n (n + 1)

private theorem restrictPoint_overBase {R : Type u} [CommRing R]
    [Algebra T R] [Algebra S R] [IsScalarTower S T R]
    (a : Spec (CommRingCat.of R) ⟶ N₁) (ha : a ≫ p₁ = Spec.algebraMap T R) :
    (a ≫ π) ≫ p₀ = Spec.algebraMap S R := by
  rw [Category.assoc, nestedHilbertCoefficientMap_overBase, ← Category.assoc, ha]
  simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [← IsScalarTower.algebraMap_eq S T R]

/-- The residual family on an affine test ring is independent of which
coefficient presentation of the nested flag is used. -/
theorem nestedHilbertResidualFamily_coefficientMap {R : Type u} [CommRing R]
    [Algebra T R] [Algebra S R] [IsScalarTower S T R]
    (a : Spec (CommRingCat.of R) ⟶ N₁) (ha : a ≫ p₁ = Spec.algebraMap T R) :
    nestedHilbertResidualFamily S n (a ≫ π) = nestedHilbertResidualFamily T n a := by
  have h := comp_nestedHilbertCoefficientMap S T n (n + 1) a ha
  have hF : nestedHilbertFirstFamily S n (n + 1) ((a ≫ π) ≫ I₀) =
      nestedHilbertFirstFamily T n (n + 1) (a ≫ I₁) := by
    rw [h, nestedHilbertClassifying_firstFamily]
  have hG : nestedHilbertSecondFamily S n (n + 1) ((a ≫ π) ≫ I₀) =
      nestedHilbertSecondFamily T n (n + 1) (a ≫ I₁) := by
    rw [h, nestedHilbertClassifying_secondFamily]
  apply AffineFamily.ext
  simp only [nestedHilbertResidualFamily, AffineFamily.residualPointFamily_ideal_eq_colon, hF, hG]

/-- The morphism to the length-one Hilbert scheme commutes with base change. -/
@[reassoc]
theorem nestedHilbertCoefficientMap_residualToHilbert :
    π ≫ nestedHilbertResidualToHilbert S n =
      nestedHilbertResidualToHilbert T n ≫ ferrersCoefficientMap S T Nat.one_pos := by
  apply schemeHom_ext_of_affine
  intro R a
  let _ : Algebra T R := affinePointAlgebra (a ≫ p₁)
  let _ : Algebra S R := ((algebraMap T R).comp (algebraMap S T)).toAlgebra
  let _ : IsScalarTower S T R := IsScalarTower.of_algebraMap_eq' rfl
  have ha : a ≫ p₁ = Spec.algebraMap T R := (affinePointAlgebra_map _).symm
  have hS := restrictPoint_overBase S T n a ha
  rw [← Category.assoc a, ← Category.assoc a,
    comp_nestedHilbertResidualToHilbert S n (a ≫ π) hS,
    comp_nestedHilbertResidualToHilbert T n a ha]
  change familyToFerrers (S := S) Nat.one_pos (nestedHilbertResidualFamily S n (a ≫ π)) =
    familyToFerrers (S := T) Nat.one_pos (nestedHilbertResidualFamily T n a) ≫ _
  rw [familyToFerrers_comp_ferrersCoefficientMap,
    nestedHilbertResidualFamily_coefficientMap S T n a ha]

private abbrev residualCoords {U R : Type u} [CommRing U] [CommRing R]
    (a : Spec (CommRingCat.of R) ⟶ nestedHilbertScheme U n (n + 1)) : PlaneVar → R :=
  fun v ↦ AffineFamily.residualPoint
    (nestedHilbertSecondFamily U n (n + 1) (a ≫ nestedHilbertInclusion U n (n + 1)))
    (nestedHilbert_affinePoint_containment U n a) (X v)

/-- The residual point in the actual affine plane commutes with the
coordinate map induced by the coefficient algebra. -/
@[reassoc]
theorem nestedHilbertCoefficientMap_residualToPlane :
    π ≫ nestedHilbertResidualToPlane S n =
      nestedHilbertResidualToPlane T n ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap S T))) := by
  apply schemeHom_ext_of_affine
  intro R a
  let _ : Algebra T R := affinePointAlgebra (a ≫ p₁)
  let _ : Algebra S R := ((algebraMap T R).comp (algebraMap S T)).toAlgebra
  let _ : IsScalarTower S T R := IsScalarTower.of_algebraMap_eq' rfl
  have ha : a ≫ p₁ = Spec.algebraMap T R := (affinePointAlgebra_map _).symm
  have hS := restrictPoint_overBase S T n a ha
  have hRes := nestedHilbertResidualFamily_coefficientMap S T n a ha
  change AffineFamily.ofPoint (residualCoords n (a ≫ π)) =
    AffineFamily.ofPoint (residualCoords n a) at hRes
  have hCoords := AffineFamily.ofPoint_injective hRes
  rw [← Category.assoc a, ← Category.assoc a,
    comp_nestedHilbertResidualToPlane S n (a ≫ π) hS,
    comp_nestedHilbertResidualToPlane T n a ha]
  change Spec.map (CommRingCat.ofHom (aeval (R := S) (residualCoords n (a ≫ π))).toRingHom) =
    Spec.map (CommRingCat.ofHom (aeval (R := T) (residualCoords n a)).toRingHom) ≫ _
  rw [hCoords, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : MvPolynomial PlaneVar S →+* R ↦ Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro p
  change aeval (R := S) (residualCoords n a) p =
    aeval (R := T) (residualCoords n a) (MvPolynomial.map (algebraMap S T) p)
  rw [aeval_def, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq S T R]

end QtSelection.Geometry.MonomialChart.Atlas
