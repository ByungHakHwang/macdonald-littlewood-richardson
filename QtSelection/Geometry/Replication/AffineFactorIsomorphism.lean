import QtSelection.Geometry.Replication.AffinePointGluing

/-!
# Comparison by affine factorization
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace QtSelection.Geometry

open MonomialChart.Atlas (schemeHom_ext_of_affine)

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- Unique lifts on affine test points glue to a lift of the scheme morphism. -/
def schemeFactorOfAffineFactors
    (h : ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ X),
      ∃! b : Spec R ⟶ Y, b ≫ g = a ≫ f) : {e : X ⟶ Y // e ≫ g = f} := by
  let U := X.affineOpenCover.openCover
  let e (i : U.I₀) : U.X i ⟶ Y := (h (X.affineOpenCover.X i) (U.f i)).exists.choose
  have he (i : U.I₀) : e i ≫ g = U.f i ≫ f :=
    (h (X.affineOpenCover.X i) (U.f i)).exists.choose_spec
  have hglue (i j : U.I₀) : pullback.fst (U.f i) (U.f j) ≫ e i =
      pullback.snd (U.f i) (U.f j) ≫ e j := by
    apply schemeHom_ext_of_affine
    intro R a
    let q := a ≫ pullback.fst (U.f i) (U.f j) ≫ U.f i
    apply (h R q).unique
    · simp only [Category.assoc, he, q]
    · simp only [Category.assoc, he, q, pullback.condition_assoc]
  refine ⟨U.glueMorphisms e hglue, ?_⟩
  apply U.hom_ext
  intro i
  rw [← Category.assoc, U.ι_glueMorphisms, he]

/-- Two schemes over the same base are isomorphic over that base if their
affine points admit unique factorizations through each other. -/
def schemeIsoOfAffineFactors
    (h : ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ X),
      ∃! b : Spec R ⟶ Y, b ≫ g = a ≫ f)
    (k : ∀ (R : CommRingCat.{u}) (b : Spec R ⟶ Y),
      ∃! a : Spec R ⟶ X, a ≫ f = b ≫ g) : X ≅ Y := by
  let a := schemeFactorOfAffineFactors f g h
  let b := schemeFactorOfAffineFactors g f k
  refine ⟨a.val, b.val, ?_, ?_⟩
  · apply schemeHom_ext_of_affine
    intro R p
    apply (k R (p ≫ a.val)).unique
    · simp only [Category.assoc, b.property]
    · simp only [Category.assoc, a.property, Category.comp_id]
  · apply schemeHom_ext_of_affine
    intro R p
    apply (h R (p ≫ b.val)).unique
    · simp only [Category.assoc, a.property]
    · simp only [Category.assoc, b.property, Category.comp_id]

theorem schemeIsoOfAffineFactors_hom_comp
    (h : ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ X),
      ∃! b : Spec R ⟶ Y, b ≫ g = a ≫ f)
    (k : ∀ (R : CommRingCat.{u}) (b : Spec R ⟶ Y),
      ∃! a : Spec R ⟶ X, a ≫ f = b ≫ g) :
    (schemeIsoOfAffineFactors f g h k).hom ≫ g = f :=
  (schemeFactorOfAffineFactors f g h).property

end QtSelection.Geometry
