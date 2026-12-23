import QtSelection.Algebra.FiniteGradedResolutionComparison
import QtSelection.Geometry.Canonical.PolynomialResolutionSheafComplex
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Native comparison maps between polynomial twist resolutions

The homogeneous matrix of each comparison component acts on the actual
twist sheaves. Equality of the composite polynomial maps gives equality
on fractions over the coordinate affine cover.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ProjSpaceCech
open AlgebraicGeometry.ProjSpace Scheme.Modules

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra QtSelection.Geometry.Cohomology

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] {n lower : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

local notation "Grade" => polynomialHomogeneousGrade R (Fin (n + 1 + 1))
local notation "F[" M "]" => polynomialModuleForProj (R := R) (n := n + 1) (lower := lower) M
local notation "Fh[" f "]" => polynomialModuleHomForProj (R := R) (n := n + 1) (lower := lower) f
local notation "Base" => (𝟙 (projectiveSpace R (n + 1))) ≫ projectiveSpaceToSpec R (n + 1)
local notation "U[" k "]" => coordinateIntersection R (n + 1) {k}

/-- Equality of composite graded maps is preserved by localization to
any finite intersection of standard opens. -/
theorem polynomialResolutionFractionMap_comp_congr
    {X Y Y' Z : FiniteGradedModule Grade lower}
    (f : FiniteGradedModule.Hom X Y) (g : FiniteGradedModule.Hom Y Z)
    (f' : FiniteGradedModule.Hom X Y') (g' : FiniteGradedModule.Hom Y' Z)
    (h : ∀ x, g.toLinearMap (f.toLinearMap x) = g'.toLinearMap (f'.toLinearMap x))
    (I : Finset (Fin (n + 1 + 1))) (x : (F[X]).sec I) :
    (Fh[g]).secMap I ((Fh[f]).secMap I x) = (Fh[g']).secMap I ((Fh[f']).secMap I x) := by
  obtain ⟨q⟩ := x
  change (Fh[g]).secMap I ((Fh[f]).secMap I (GradedModule.sec.mk (F[X]) I q)) =
    (Fh[g']).secMap I ((Fh[f']).secMap I (GradedModule.sec.mk (F[X]) I q))
  simp only [GradedModule.Hom.secMap_mk, polynomialModuleHomForProj_apply]
  apply (GradedModule.sec_mk_eq (F[Z]) I).mpr
  refine ⟨0, fun _ _ ↦ rfl, ?_⟩
  dsimp only
  rw [h]

/-- Homogeneous matrix morphisms of actual finite twist sheaves preserve
commuting squares of their original polynomial maps. -/
theorem polynomialResolutionTwistSheafMap_comp_congr
    {X Y Y' Z : FiniteGradedModule Grade lower}
    (bX : FiniteGradedModule.HomogeneousBasis X) (bY : FiniteGradedModule.HomogeneousBasis Y)
    (bY' : FiniteGradedModule.HomogeneousBasis Y') (bZ : FiniteGradedModule.HomogeneousBasis Z)
    (f : FiniteGradedModule.Hom X Y) (g : FiniteGradedModule.Hom Y Z)
    (f' : FiniteGradedModule.Hom X Y') (g' : FiniteGradedModule.Hom Y' Z)
    (h : ∀ x, g.toLinearMap (f.toLinearMap x) = g'.toLinearMap (f'.toLinearMap x)) :
    polynomialResolutionTwistSheafMap f bX bY ≫ polynomialResolutionTwistSheafMap g bY bZ =
      polynomialResolutionTwistSheafMap f' bX bY' ≫ polynomialResolutionTwistSheafMap g' bY' bZ := by
  let : (projectiveTwistSheafBiproduct R n bX.degree).IsQuasicoherent :=
    projectiveTwistSheafBiproduct_isQuasicoherent R n bX.degree
  let : (projectiveTwistSheafBiproduct R n bZ.degree).IsQuasicoherent :=
    projectiveTwistSheafBiproduct_isQuasicoherent R n bZ.degree
  apply schemeModule_hom_ext_of_affineCover_sections _ _
    (fun k : Fin (n + 1 + 1) ↦ coordinateIntersection R (n + 1) {k})
    isAffineOpen_coordinateIntersection_singleton exists_mem_coordinateIntersection_singleton
  intro k
  let hk := Finset.mem_singleton_self k
  ext s
  obtain ⟨x, rfl⟩ := (polynomialResolutionTwistSectionEquiv k hk bX).surjective s
  simp only [Hom.comp_app, AddCommGrpCat.comp_apply, polynomialResolutionTwistSheafMap_fraction_action]
  exact congrArg (polynomialResolutionTwistSectionEquiv k hk bZ)
    (polynomialResolutionFractionMap_comp_congr f g f' g' h {k} x)

variable {M N : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (n + 1 + 1))) lower} {lP lQ : ℕ}
variable {P : FiniteGradedFreeResolution M lP} {Q : FiniteGradedFreeResolution N lQ}
variable {f : FiniteGradedModule.Hom M N} (c : FiniteGradedFreeResolution.Comparison P Q f)

private abbrev comparisonTwistTerm (i : ℕ) : (projectiveSpace R (n + 1)).Modules :=
  polynomialResolutionTwistTerm (R := R) (m := n) (lower := lower) (M := M) P i

/-- The actual polynomial matrix on the two finite biproducts of twists. -/
def polynomialResolutionTwistComparisonComponent (i : ℕ) :
    comparisonTwistTerm (P := P) i ⟶ comparisonTwistTerm (P := Q) i :=
  polynomialResolutionTwistSheafMap (R := R) (m := n) (lower := lower) (M := P.term i) (N := Q.term i)
    (FiniteGradedFreeResolution.Comparison.component c i) (P.homogeneousBasis i) (Q.homogeneousBasis i)

/-- A graded comparison of polynomial resolutions induces an actual chain
map between their native twist complexes. -/
def polynomialResolutionTwistComparison :
    polynomialResolutionTwistComplex (R := R) (m := n) (lower := lower) (M := M) P ⟶
      polynomialResolutionTwistComplex (R := R) (m := n) (lower := lower) (M := N) Q where
  f := polynomialResolutionTwistComparisonComponent (R := R) (n := n) (lower := lower) c
  comm' i j h := by
    change j + 1 = i at h
    subst i
    rw [polynomialResolutionTwistComplex_d, polynomialResolutionTwistComplex_d]
    exact polynomialResolutionTwistSheafMap_comp_congr _ _ _ _ _ _ _ _ (c.differential_comm j)

@[simp]
theorem polynomialResolutionTwistComparison_f (i : ℕ) :
    (polynomialResolutionTwistComparison (n := n) c).f i =
      polynomialResolutionTwistComparisonComponent (n := n) c i := rfl

/-- The actual comparison on a coordinate intersection applies the
homogeneous module component to the fraction numerator. -/
theorem polynomialResolutionTwistComparison_fraction_action
    {I : Finset (Fin (n + 1 + 1))} (k : Fin (n + 1 + 1)) (hk : k ∈ I) (i : ℕ)
    (x : (F[P.term i]).sec I) :
    ((polynomialResolutionTwistComparison (n := n) c).f i).app (coordinateIntersection R (n + 1) I)
      (polynomialResolutionTwistSectionEquiv k hk (P.homogeneousBasis i) x) =
    polynomialResolutionTwistSectionEquiv k hk (Q.homogeneousBasis i) ((Fh[c.component i]).secMap I x) :=
  polynomialResolutionTwistSheafMap_fraction_action k hk _ _ _ x

/-- If the original sheaf maps and augmentations have the prescribed fraction
descriptions, the comparison of twist complexes commutes with the actual
augmentations. -/
theorem polynomialResolutionTwistComparison_augmentation_comm
    {M' N' : (projectiveSpace R (n + 1)).Modules} [N'.IsQuasicoherent] (f' : M' ⟶ N')
    (εP : comparisonTwistTerm (P := P) 0 ⟶ M')
    (εQ : comparisonTwistTerm (P := Q) 0 ⟶ N')
    (eM : ∀ k : Fin (n + 1 + 1), (F[M]).sec {k} ≃ₗ[R] sectionModuleOverBase Base M' (U[k]))
    (eN : ∀ k : Fin (n + 1 + 1), (F[N]).sec {k} ≃ₗ[R] sectionModuleOverBase Base N' (U[k]))
    (hP : ∀ k (x : (F[P.term 0]).sec {k}),
      εP.app (U[k]) (polynomialResolutionTwistSectionEquiv k (Finset.mem_singleton_self k)
        (P.homogeneousBasis 0) x) = eM k ((Fh[P.augmentation]).secMap {k} x))
    (hQ : ∀ k (x : (F[Q.term 0]).sec {k}),
      εQ.app (U[k]) (polynomialResolutionTwistSectionEquiv k (Finset.mem_singleton_self k)
        (Q.homogeneousBasis 0) x) = eN k ((Fh[Q.augmentation]).secMap {k} x))
    (hf : ∀ k (x : (F[M]).sec {k}), f'.app (U[k]) (eM k x) = eN k ((Fh[f]).secMap {k} x)) :
    (polynomialResolutionTwistComparison (n := n) c).f 0 ≫ εQ = εP ≫ f' := by
  let : ((polynomialResolutionTwistComplex (R := R) (m := n) (M := M) P).X 0).IsQuasicoherent :=
    polynomialResolutionTwistTerm_isQuasicoherent (R := R) (m := n) (M := M) P 0
  apply schemeModule_hom_ext_of_affineCover_sections _ _ (fun k : Fin (n + 1 + 1) ↦ U[k])
    isAffineOpen_coordinateIntersection_singleton exists_mem_coordinateIntersection_singleton
  intro k
  let hk := Finset.mem_singleton_self k
  ext s
  obtain ⟨x, rfl⟩ := (polynomialResolutionTwistSectionEquiv k hk (P.homogeneousBasis 0)).surjective s
  simp only [Hom.comp_app, AddCommGrpCat.comp_apply, polynomialResolutionTwistComparison_fraction_action]
  calc
    _ = eN k ((Fh[Q.augmentation]).secMap {k} ((Fh[c.component 0]).secMap {k} x)) := hQ k _
    _ = eN k ((Fh[f]).secMap {k} ((Fh[P.augmentation]).secMap {k} x)) :=
      congrArg (eN k) (polynomialResolutionFractionMap_comp_congr (c.component 0) Q.augmentation
        P.augmentation f c.augmentation_comm {k} x)
    _ = f'.app (U[k]) (eM k ((Fh[P.augmentation]).secMap {k} x)) := (hf k _).symm
    _ = _ := congrArg (f'.app (U[k])) (hP k x).symm

end QtSelection.Geometry.Canonical.ProjectiveSpace
