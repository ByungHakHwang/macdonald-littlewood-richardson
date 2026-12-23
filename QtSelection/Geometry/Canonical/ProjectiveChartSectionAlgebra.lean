import QtSelection.Geometry.Canonical.ProjectiveChartPolynomial
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.RelativeCotangent
import QtSelection.Upstream.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafCocycle
import Mathlib.RingTheory.Smooth.Basic

/-!
# Algebra on the actual section rings of projective charts

The coordinate localization isomorphism preserves the affine base
algebra and identifies its fractional coordinates with the actual ratio
sections.
-/

noncomputable section

open MvPolynomial HomogeneousLocalization
open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The base algebra acts on an open subset through any affine scheme that
the open subset maps to over the base. -/
private theorem affineBaseSections_app_of_affine {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (U : X.Opens) {A : CommRingCat.{u}} (g : U.toScheme ⟶ Spec A)
    (a : CommRingCat.of R ⟶ A) (hf : U.ι ≫ f = g ≫ Spec.map a) (s : A ⟶ Γ(X, U))
    (hs : g.appTop = (Scheme.ΓSpecIso A).hom ≫ s ≫ U.topIso.inv) :
    (affineBaseSections R f).app (op U) = a ≫ s := by
  have hres : U.ι.appTop ≫ U.topIso.hom = X.presheaf.map U.leTop.op := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
    rfl
  change (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop ≫ X.presheaf.map U.leTop.op = _
  rw [← hres, ← Category.assoc f.appTop, ← Scheme.Hom.comp_appTop, hf, Scheme.Hom.comp_appTop]
  simp only [Category.assoc]
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc a, hs]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) R
local notation "P" => projectiveSpace R n
local notation "V" => standardOpen R n

/-- The affine base action on standard-open sections is the action on
the native homogeneous localization. -/
theorem projectiveChart_affineBaseSections (i : Fin (n + 1)) :
    (affineBaseSections R (projectiveSpaceToSpec R n)).app (op (V i)) =
      CommRingCat.ofHom (algebraMap R (Away 𝒜 (X i))) ≫ Proj.awayToSection 𝒜 (X i) :=
  let e := Proj.basicOpenIsoSpec 𝒜 (X i) (X_mem_one R n i) one_pos
  affineBaseSections_app_of_affine (projectiveSpaceToSpec R n) (V i) (Proj.basicOpenToSpec 𝒜 (X i)) _
    (((Iso.inv_comp_eq e).mp ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ π R n) (Proj.basicOpenIsoSpec_inv_ι 𝒜 (X i) (X_mem_one R n i) one_pos)).trans
        (awayι_comp_π R n i)))).trans
      (congrArg (· ≫ _) (Proj.basicOpenIsoSpec_hom 𝒜 (X i) (X_mem_one R n i) one_pos)))
    (Proj.awayToSection 𝒜 (X i)) (Proj.basicOpenToSpec_app_top 𝒜 (X i))

/-- Functions on an open subset of projective space carry their affine base
algebra through the actual structure morphism. -/
@[instance_reducible] def projectiveSectionAlgebra (U : (P).Opens) : Algebra R Γ(P, U) :=
  ((affineBaseSections R (projectiveSpaceToSpec R n)).app (op U)).hom.toAlgebra

attribute [local instance] projectiveSectionAlgebra

/-- The degree-zero localization isomorphism on actual chart sections is an
isomorphism of algebras over the affine coefficient ring. -/
def projectiveChartSectionAlgebraEquiv (i : Fin (n + 1)) :
    Away 𝒜 (X i) ≃ₐ[R] Γ(P, V i) :=
  { (Proj.basicOpenIsoAway 𝒜 (X i) (X_mem_one R n i) one_pos).commRingCatIsoToRingEquiv with
    commutes' := fun r =>
      (congrArg (fun g : CommRingCat.of R ⟶ Γ(P, V i) => g r)
        (projectiveChart_affineBaseSections R n i)).symm }

@[simp] theorem projectiveChartSectionAlgebraEquiv_ratio (i j : Fin (n + 1)) :
    projectiveChartSectionAlgebraEquiv R n i (ratio R n i j) =
      coordinateRatioSection R n i j :=
  rfl

/-- The section algebra of a standard open is polynomial over the coefficient algebra. -/
def projectiveChartSectionPolynomialEquiv (i : Fin (n + 1)) :
    MvPolynomial {j : Fin (n + 1) // j ≠ i} R ≃ₐ[R] Γ(P, V i) :=
  (ProjectiveCech.projectiveChartPolynomialEquiv R n i).trans
    (projectiveChartSectionAlgebraEquiv R n i)

/-- The section algebra of a standard open is formally smooth over the coefficient algebra. -/
theorem projectiveChartSection_formallySmooth (i : Fin (n + 1)) :
    Algebra.FormallySmooth R Γ(P, V i) :=
  Algebra.FormallySmooth.of_equiv (projectiveChartSectionPolynomialEquiv R n i)

end QtSelection.Geometry.Canonical.ProjectiveSpace
