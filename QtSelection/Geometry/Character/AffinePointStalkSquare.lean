import QtSelection.Geometry.Character.AffinePointStalkTangent

/-!
# Naturality of affine germ maps

For a commutative diagram presenting a scheme map in two affine opens, the
affine germ maps commute with the actual map on the literal stalks.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

universe u


variable {A B : Type u} [CommRing A] [CommRing B] {X Y : Scheme.{u}}

section Transport

variable (a : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion a]
  (x : PrimeSpectrum A) (z : Y) (hz : a x = z)

/-- The affine germ map with its target point written as a specified
equal point of the ambient scheme. -/
def affineOpenStalkRingHomAt : A →+* Y.presheaf.stalk z :=
  hz ▸ affineOpenStalkRingHom a x

/-- Transport of the point preserves the localization description. -/
theorem affineOpenStalkRingHomAt_isLocalization :
    let : Algebra A (Y.presheaf.stalk z) := (affineOpenStalkRingHomAt a x z hz).toAlgebra
    IsLocalization x.asIdeal.primeCompl (Y.presheaf.stalk z) := by
  subst z
  exact affineOpenStalkRingHom_isLocalization a x

@[reassoc] theorem specMap_affineOpenStalkRingHomAt :
    Spec.map (CommRingCat.ofHom (affineOpenStalkRingHomAt a x z hz)) ≫ a = Y.fromSpecStalk z := by
  subst z
  exact specMap_affineOpenStalkRingHom a x

end Transport

section Square

variable (j : X ⟶ Y)
  (a : Spec (CommRingCat.of A) ⟶ Y)
  (b : Spec (CommRingCat.of B) ⟶ X) (f : A →+* B)
  (hf : Spec.map (CommRingCat.ofHom f) ≫ a = b ≫ j) (y : PrimeSpectrum B)

include hf in
private theorem affineStalkSquare_point : a (y.comap f) = j (b y) :=
  congrArg (fun g : Spec (CommRingCat.of B) ⟶ Y ↦ g y) hf

variable [IsOpenImmersion a]

/-- The germ map from the ambient affine ring to the actual ambient stalk
at the image of the point on the graph chart. -/
def ambientAffineGermOfCommSq : A →+* Y.presheaf.stalk (j (b y)) :=
  affineOpenStalkRingHomAt a (y.comap f) (j (b y)) (affineStalkSquare_point j a b f hf y)

theorem ambientAffineGermOfCommSq_isLocalization :
    let : Algebra A (Y.presheaf.stalk (j (b y))) :=
      (ambientAffineGermOfCommSq j a b f hf y).toAlgebra
    IsLocalization (y.comap f).asIdeal.primeCompl (Y.presheaf.stalk (j (b y))) :=
  affineOpenStalkRingHomAt_isLocalization _ _ _ _

@[reassoc] theorem specMap_ambientAffineGermOfCommSq :
    Spec.map (CommRingCat.ofHom (ambientAffineGermOfCommSq j a b f hf y)) ≫ a =
      Y.fromSpecStalk (j (b y)) :=
  specMap_affineOpenStalkRingHomAt _ _ _ _

variable [IsOpenImmersion b]

/-- The actual map on stalks intertwines the two maps that send affine
functions to their germs. -/
theorem stalkMap_comp_ambientAffineGermOfCommSq :
    (j.stalkMap (b y)).hom.comp (ambientAffineGermOfCommSq j a b f hf y) =
      (affineOpenStalkRingHom b y).comp f := by
  let g := CommRingCat.ofHom (ambientAffineGermOfCommSq j a b f hf y)
  let k := CommRingCat.ofHom (affineOpenStalkRingHom b y)
  have h : Spec.map (g ≫ j.stalkMap (b y)) = Spec.map (CommRingCat.ofHom f ≫ k) := by
    apply (cancel_mono a).mp
    calc
      _ = X.fromSpecStalk (b y) ≫ j := by
        rw [Spec.map_comp, Category.assoc]
        dsimp only [g]
        rw [specMap_ambientAffineGermOfCommSq,
          Scheme.SpecMap_stalkMap_fromSpecStalk]
      _ = _ := by
        symm
        rw [Spec.map_comp, Category.assoc, hf, ← Category.assoc]
        dsimp only [k]
        rw [specMap_affineOpenStalkRingHom]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

end Square

end QtSelection.Geometry.Character
