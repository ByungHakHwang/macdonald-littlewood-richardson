import QtSelection.Geometry.MonomialChart.Atlas.TautologicalDeterminantSheaf

/-!
# Affine determinant coordinates in a classified family
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart

universe u


variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {n : ℕ} (f : X ⟶ hilbertScheme S n)
  {R : Type u} [CommRing R] [Algebra S R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)

/-- Use the coordinate quotient of any specified family classified by the
affine chart to read the global determinant dual. -/
def hilbertFamilyDeterminantDualSheafAffineIsoOfFamily
    (F : AffineFamily PlaneVar R n) (hF : familyOfAffineHilbertPoint S n (j ≫ f) = F) :
    (hilbertFamilyDeterminantDualSheaf S a f).restrict j ≅
      tilde (ModuleCat.of R (Module.Dual R (⋀[R]^n (Plane (R := R) ⧸ F.ideal)))) := by
  cases hF
  exact hilbertFamilyDeterminantDualSheafAffineIso S a f j hj

end QtSelection.Geometry.MonomialChart.Atlas
