import QtSelection.Geometry.Canonical.PolynomialResolutionTwistDualTerms
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistInternalHomMatrices

/-!
# The actual internal Hom dual of a polynomial twist resolution

The reflected cochain complex of maps into the relative canonical line has
complementary positive twist families as its terms. Its differential and the
maps induced from polynomial comparison matrices have transposed entries.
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

private theorem internalHomSquare_comp_sourceIso {X : Scheme.{u}}
    (L : X.Modules) {A B A' B' C D : X.Modules}
    (eA : A ≅ A') (eB : B ≅ B')
    (α : C ≅ schemeModuleInternalHom A' L) (β : D ≅ schemeModuleInternalHom B' L)
    (f : A ⟶ B) (g : A' ⟶ B') (g' : D ⟶ C)
    (h : f ≫ eB.hom = eA.hom ≫ g)
    (h' : β.hom ≫ schemeModuleInternalHomPrecomp g = g' ≫ α.hom) :
    (β ≪≫ schemeModuleInternalHomSourceIso eB L).hom ≫ schemeModuleInternalHomPrecomp f =
      g' ≫ (α ≪≫ schemeModuleInternalHomSourceIso eA L).hom := by
  simp only [Iso.trans_hom, Category.assoc,
    schemeModuleInternalHomSourceIso_naturality eA eB f g h L]
  rw [← Category.assoc β.hom, h', Category.assoc]

/-- The transpose of the original resolution differential on positive complementary families. -/
def polynomialResolutionTwistComplementDifferential [Nontrivial R] (hLower : K ≤ lower) (i : ℕ) :
    polynomialResolutionTwistComplementTerm P i ⟶ polynomialResolutionTwistComplementTerm P (i + 1) :=
  projectivePositiveTwistSheafMatrixMap R m (P.homogeneousBasis (i + 1)).degree
    (polynomialResolutionTwistComplementDegree P (i + 1)) (P.homogeneousBasis i).degree
    (polynomialResolutionTwistComplementDegree P i) (polynomialResolutionTwistComplementDegree_add P hLower (i + 1))
    (polynomialResolutionTwistComplementDegree_add P hLower i)
    (polynomialResolutionTwistEntry (P.differential i) (P.homogeneousBasis (i + 1)) (P.homogeneousBasis i))

/-- The square of `internalHomSquare_comp_sourceIso` with free objects in the conclusion. The
caller chooses the spelling of the objects, so the result has the spelling of its consumer. -/
private theorem internalHomSquare_named {X : Scheme.{u}}
    (L : X.Modules) {A B A' B' C D C₀ D₀ E E' : X.Modules}
    (eA : A ≅ A') (eB : B ≅ B')
    (α : C₀ ≅ schemeModuleInternalHom A' L) (β : D₀ ≅ schemeModuleInternalHom B' L)
    (f : A ⟶ B) (g gM : A' ⟶ B') (g' : D ⟶ C) (gP : D₀ ⟶ C₀)
    (φ : C ⟶ E) (ψ : D ⟶ E') (d : E' ⟶ E)
    (hC : C = C₀) (hD : D = D₀) (hE : E = schemeModuleInternalHom A L)
    (hE' : E' = schemeModuleInternalHom B L)
    (hφ : HEq φ (α ≪≫ schemeModuleInternalHomSourceIso eA L).hom)
    (hψ : HEq ψ (β ≪≫ schemeModuleInternalHomSourceIso eB L).hom)
    (hd : HEq d (schemeModuleInternalHomPrecomp (N := L) f))
    (h : f ≫ eB.hom = eA.hom ≫ g)
    (hg : g = gM) (hg' : HEq g' gP)
    (h' : β.hom ≫ schemeModuleInternalHomPrecomp gM = gP ≫ α.hom) :
    ψ ≫ d = g' ≫ φ := by
  subst hC hD hE hE'
  obtain rfl := eq_of_heq hφ
  obtain rfl := eq_of_heq hψ
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hg'
  exact internalHomSquare_comp_sourceIso L eA eB α β f gM _
    (h.trans (congrArg (eA.hom ≫ ·) hg)) h'

set_option linter.defProp false in
/-- The differential on the reflected dual is the complementary positive transpose. -/
def polynomialResolutionTwistDualTermIso_d [Nontrivial R] (hLower : K ≤ lower)
    {i : ℕ} {p : ℤ} (h : (i : ℤ) = p) (h' : ((i + 1 : ℕ) : ℤ) = p + 1) :=
  let a := (P.homogeneousBasis (i + 1)).degree
  let c := polynomialResolutionTwistComplementDegree P (i + 1)
  let b := (P.homogeneousBasis i).degree
  let d := polynomialResolutionTwistComplementDegree P i
  let ha := polynomialResolutionTwistComplementDegree_add P hLower (i + 1)
  let hb := polynomialResolutionTwistComplementDegree_add P hLower i
  let entries := polynomialResolutionTwistEntry (P.differential i)
    (P.homogeneousBasis (i + 1)) (P.homogeneousBasis i)
  let hn := congrArg (fun z : ℤ => -z) h
  let hn' := congrArg (fun z : ℤ => -z) h'
  let E := polynomialResolutionTwistCochainTermIso P hn'
  let F := polynomialResolutionTwistCochainTermIso P hn
  let D := polynomialResolutionTwistDualComplex P
  let gP := projectivePositiveTwistSheafMatrixMap R m a c b d ha hb entries
  internalHomSquare_named ω E F
    (C := projectivePositiveTwistBiproduct R m c) (D := projectivePositiveTwistBiproduct R m d)
    (projectiveTwistSheafComplementInternalHomIso R m a c ha)
    (projectiveTwistSheafComplementInternalHomIso R m b d hb)
    ((polynomialResolutionTwistCochainComplex P).d (-(p + 1)) (-p))
    (polynomialResolutionTwistDifferential P i) (projectiveTwistSheafMatrixMap R m a b entries) gP gP
    (@Iso.hom _ _ (projectivePositiveTwistBiproduct R m c) _ (polynomialResolutionTwistDualTermIso P hLower h'))
    (@Iso.hom _ _ (projectivePositiveTwistBiproduct R m d) _ (polynomialResolutionTwistDualTermIso P hLower h))
    (D.d p (p + 1)) rfl rfl rfl rfl HEq.rfl HEq.rfl (heq_of_eq (schemeModuleReflectedInternalHom_d _ ω p))
    (polynomialResolutionTwistCochainTermIso_d P i hn' hn) rfl HEq.rfl
    (projectiveTwistSheafComplementInternalHomIso_precomp_matrix R m a c b d ha hb entries)

set_option linter.defProp false in
/-- A comparison map of the actual resolutions acts by the transposed positive matrix. -/
def polynomialResolutionTwistDualTermIso_map_matrix [Nontrivial R] (hLower : K ≤ lower)
    {Q : FiniteGradedFreeResolution M' length'}
    (f : polynomialResolutionTwistComplex P ⟶ polynomialResolutionTwistComplex Q)
    {i : ℕ} {p : ℤ} (h : (i : ℤ) = p)
    (a : ∀ j k, ProjectiveTwistMatrixEntry R m ((P.homogeneousBasis i).degree k) ((Q.homogeneousBasis i).degree j))
    (ha : f.f i = projectiveTwistSheafMatrixMap R m (P.homogeneousBasis i).degree (Q.homogeneousBasis i).degree a) :=
  let A := (P.homogeneousBasis i).degree
  let C := polynomialResolutionTwistComplementDegree P i
  let B := (Q.homogeneousBasis i).degree
  let D := polynomialResolutionTwistComplementDegree Q i
  let hA := polynomialResolutionTwistComplementDegree_add P hLower i
  let hB := polynomialResolutionTwistComplementDegree_add Q hLower i
  let hn := congrArg (fun z : ℤ => -z) h
  let E := polynomialResolutionTwistCochainTermIso P hn
  let F := polynomialResolutionTwistCochainTermIso Q hn
  let gP := projectivePositiveTwistSheafMatrixMap R m A C B D hA hB a
  internalHomSquare_named ω E F
    (C := projectivePositiveTwistBiproduct R m C) (D := projectivePositiveTwistBiproduct R m D)
    (projectiveTwistSheafComplementInternalHomIso R m A C hA)
    (projectiveTwistSheafComplementInternalHomIso R m B D hB)
    ((polynomialResolutionTwistCochainMap P f).f (-p))
    (f.f i) (projectiveTwistSheafMatrixMap R m A B a) gP gP
    (@Iso.hom _ _ (projectivePositiveTwistBiproduct R m C) _ (polynomialResolutionTwistDualTermIso P hLower h))
    (@Iso.hom _ _ (projectivePositiveTwistBiproduct R m D) _ (polynomialResolutionTwistDualTermIso Q hLower h))
    ((polynomialResolutionTwistDualMap P f).f p) rfl rfl rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (schemeModuleReflectedInternalHomMap_f (polynomialResolutionTwistCochainMap P f) ω p))
    (polynomialResolutionTwistCochainTermIso_map P f hn) ha HEq.rfl
    (projectiveTwistSheafComplementInternalHomIso_precomp_matrix R m A C B D hA hB a)

end QtSelection.Geometry.Canonical.ProjectiveSpace
