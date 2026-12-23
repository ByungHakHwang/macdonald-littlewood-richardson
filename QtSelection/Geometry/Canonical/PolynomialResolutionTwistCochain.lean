import QtSelection.Geometry.Canonical.PolynomialResolutionSheafComplex
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Native twist resolutions in integral cochain degrees

The degree `i` term of a polynomial twist resolution occupies cochain degree
`-i`. The extension maps preserve its native differentials and comparison maps.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits
open HomologicalComplex CochainComplex

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {m lower length length' : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "e" => ComplexShape.embeddingUpIntLE 0
local notation "C[" P "]" => polynomialResolutionTwistComplex (R := R) (m := m) (lower := lower) P
local notation "term[" P "]" => polynomialResolutionTwistTerm (R := R) (m := m) (lower := lower) P

variable {M M' : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
variable (P : FiniteGradedFreeResolution M length)

private theorem embedding_eq_of_neg {i : ℕ} {p : ℤ} (h : -(i : ℤ) = p) : (e).f i = p := by
  simpa only [ComplexShape.embeddingUpIntLE_f, zero_sub] using h

/-- Place the actual twist resolution in nonpositive integral cochain degrees. -/
abbrev polynomialResolutionTwistCochainComplex : CochainComplex (projectiveSpace R (m + 1)).Modules ℤ :=
  (C[P]).extend e

/-- Identify a term of the extension with its original twist family. -/
def polynomialResolutionTwistCochainTermIso {i : ℕ} {p : ℤ} (h : -(i : ℤ) = p) :
    (polynomialResolutionTwistCochainComplex P).X p ≅ term[P] i :=
  (C[P]).extendXIso e (embedding_eq_of_neg h)

@[reassoc]
theorem polynomialResolutionTwistCochainTermIso_d (i : ℕ) {p q : ℤ}
    (hp : -((i + 1 : ℕ) : ℤ) = p) (hq : -(i : ℤ) = q) :
    (polynomialResolutionTwistCochainComplex P).d p q ≫
        (polynomialResolutionTwistCochainTermIso P hq).hom =
      (polynomialResolutionTwistCochainTermIso P hp).hom ≫
        polynomialResolutionTwistDifferential (R := R) (m := m) (lower := lower) P i := by
  simp only [polynomialResolutionTwistCochainComplex, polynomialResolutionTwistCochainTermIso,
    (C[P]).extend_d_eq e (embedding_eq_of_neg hp) (embedding_eq_of_neg hq),
    polynomialResolutionTwistComplex_d, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The same comparison map after extending both resolutions to cochains. -/
abbrev polynomialResolutionTwistCochainMap {Q : FiniteGradedFreeResolution M' length'}
    (f : C[P] ⟶ C[Q]) :
    polynomialResolutionTwistCochainComplex P ⟶ polynomialResolutionTwistCochainComplex Q :=
  extendMap f e

@[reassoc]
theorem polynomialResolutionTwistCochainTermIso_map {Q : FiniteGradedFreeResolution M' length'}
    (f : C[P] ⟶ C[Q])
    {i : ℕ} {p : ℤ} (h : -(i : ℤ) = p) :
    (polynomialResolutionTwistCochainMap P f).f p ≫
        (polynomialResolutionTwistCochainTermIso Q h).hom =
      (polynomialResolutionTwistCochainTermIso P h).hom ≫ f.f i := by
  simp only [polynomialResolutionTwistCochainMap, polynomialResolutionTwistCochainTermIso,
    extendMap_f f e (embedding_eq_of_neg h), Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem polynomialResolutionTwistCochainComplex_isStrictlyGE [Nontrivial R] :
    (polynomialResolutionTwistCochainComplex P).IsStrictlyGE (-(length : ℤ)) := by
  rw [isStrictlyGE_iff]
  intro p hp
  let i := (-p).toNat
  have hi : -(i : ℤ) = p := by dsimp [i]; omega
  have hlen : length < i := by omega
  exact (polynomialResolutionTwistTerm_isZero (R := R) (m := m) (lower := lower) P hlen).of_iso
    (polynomialResolutionTwistCochainTermIso P hi)

end QtSelection.Geometry.Canonical.ProjectiveSpace
