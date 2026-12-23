import QtSelection.Geometry.Canonical.AffineStalkAlgebraEquiv

/-!
# Absolute cotangent ranks along morphisms inducing stalk isomorphisms
-/

noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential

namespace QtSelection.Geometry

universe u


variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}

/-- The dimension of the cotangent module of an algebra over its coefficient ring. -/
def algebraCotangentRank (K R : Type u) [CommRing K] [CommRing R] [Algebra K R] : ℕ :=
  Module.finrank R Ω[R⁄K]

/-- The cotangent rank over the affine coefficient ring at a scheme point. -/
def structureStalkCotangentRank (π : X ⟶ Spec (CommRingCat.of K)) (x : X) : ℕ :=
  let S := X.presheaf.stalk x
  let : Algebra K S := (structureStalkMap π x).hom.toAlgebra
  algebraCotangentRank K S

/-- A map that induces an isomorphism on the local rings preserves the
absolute cotangent rank at a smooth point of its target. -/
theorem structureStalkCotangentRank_comp_of_isIso (π : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFinitePresentation π] (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)]
    (hx : f x ∈ π.smoothLocus) :
    structureStalkCotangentRank (f ≫ π) x = structureStalkCotangentRank π (f x) := by
  let S := Y.presheaf.stalk (f x)
  let T := X.presheaf.stalk x
  let : Algebra K S := (structureStalkMap π (f x)).hom.toAlgebra
  let : Algebra K T := (structureStalkMap (f ≫ π) x).hom.toAlgebra
  let : Algebra.FormallySmooth K S := structureStalkMap_formallySmooth_of_mem_smoothLocus π (f x) hx
  let : Algebra.EssFiniteType K S := structureStalkMap_essFiniteType π (f x)
  let : Module.Free S Ω[S⁄K] := Module.free_of_flat_of_isLocalRing
  let e : S ≃ₐ[K] T := structureStalkAlgebraEquiv π f x
  exact (finrank_kaehler_eq_of_algEquiv e).symm

end QtSelection.Geometry
