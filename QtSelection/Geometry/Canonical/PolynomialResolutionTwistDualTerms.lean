import QtSelection.Geometry.Canonical.PolynomialResolutionTwistCochain
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistComplementInternalHom
import QtSelection.Geometry.Canonical.SchemeModuleReflectedInternalHom

/-!
# The actual internal Hom dual of a polynomial twist resolution

The reflected cochain complex of maps into the relative canonical line has
complementary positive twist families as its terms.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits
open CochainComplex

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

variable {R : Type u} [CommRing R] {m lower length length' : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra CategoryTheory.Abelian.hasFiniteBiproducts

local notation "K" => (m + 1 + 1)
local notation "ω" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R (m + 1)) (m + 1)

variable {M M' : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
variable (P : FiniteGradedFreeResolution M length)

/-- The reflected internal-Hom complex into the actual projective canonical line. -/
abbrev polynomialResolutionTwistDualComplex : CochainComplex (projectiveSpace R (m + 1)).Modules ℤ :=
  schemeModuleReflectedInternalHom (polynomialResolutionTwistCochainComplex P) ω

theorem polynomialResolutionTwistDualComplex_isStrictlyGE :
    (polynomialResolutionTwistDualComplex P).IsStrictlyGE 0 := by
  simpa only [neg_zero] using schemeModuleReflectedInternalHom_isStrictlyGE
    (polynomialResolutionTwistCochainComplex P) ω 0

theorem polynomialResolutionTwistDualComplex_isStrictlyLE [Nontrivial R] :
    (polynomialResolutionTwistDualComplex P).IsStrictlyLE (length : ℤ) := by
  let _ : (polynomialResolutionTwistCochainComplex P).IsStrictlyGE (-(length : ℤ)) :=
    polynomialResolutionTwistCochainComplex_isStrictlyGE P
  simpa only [neg_neg] using schemeModuleReflectedInternalHom_isStrictlyLE
    (polynomialResolutionTwistCochainComplex P) ω (-(length : ℤ))

/-- The actual contravariant cochain map induced by a chain map of twist resolutions. -/
abbrev polynomialResolutionTwistDualMap {Q : FiniteGradedFreeResolution M' length'}
    (f : polynomialResolutionTwistComplex P ⟶ polynomialResolutionTwistComplex Q) :
    polynomialResolutionTwistDualComplex Q ⟶ polynomialResolutionTwistDualComplex P :=
  schemeModuleReflectedInternalHomMap (polynomialResolutionTwistCochainMap P f) ω

/-- The positive degree complementary to a negative twist in a resolution. -/
def polynomialResolutionTwistComplementDegree (i : ℕ) (j : Fin (P.homogeneousBasis i).rank) : ℕ :=
  (P.homogeneousBasis i).degree j - K

theorem polynomialResolutionTwistComplementDegree_add [Nontrivial R] (hLower : K ≤ lower)
    (i : ℕ) (j : Fin (P.homogeneousBasis i).rank) :
    (P.homogeneousBasis i).degree j = K + polynomialResolutionTwistComplementDegree P i j := by
  have h := hLower.trans ((P.homogeneousBasis i).le_degree j)
  unfold polynomialResolutionTwistComplementDegree
  omega

/-- The family of positive twists complementary to one resolution term. -/
abbrev polynomialResolutionTwistComplementTerm (i : ℕ) : (projectiveSpace R (m + 1)).Modules :=
  finiteSheafBiproduct fun j => positiveTwistingSheaf R (m + 1) (polynomialResolutionTwistComplementDegree P i j)

/-- The complementary positive family identifies with the degree of the actual dual complex. -/
def polynomialResolutionTwistDualTermIso [Nontrivial R] (hLower : K ≤ lower)
    {i : ℕ} {p : ℤ} (h : (i : ℤ) = p) :
    polynomialResolutionTwistComplementTerm P i ≅ (polynomialResolutionTwistDualComplex P).X p :=
  projectiveTwistSheafComplementInternalHomIso R m (P.homogeneousBasis i).degree
      (polynomialResolutionTwistComplementDegree P i) (polynomialResolutionTwistComplementDegree_add P hLower i) ≪≫
    schemeModuleInternalHomSourceIso
      (polynomialResolutionTwistCochainTermIso P (congrArg (fun z : ℤ => -z) h)) ω

end QtSelection.Geometry.Canonical.ProjectiveSpace
