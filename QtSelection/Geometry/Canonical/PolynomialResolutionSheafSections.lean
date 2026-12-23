import QtSelection.Geometry.Canonical.PolynomialResolutionSheafMatrices
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Actual sections of a polynomial resolution's twist terms
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ProjSpaceCech Opposite
open AlgebraicGeometry.ProjSpace Scheme.Modules
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {m lower : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "pDim" => (m + 1)
local notation "B" => (𝟙 (projectiveSpace R (m + 1))) ≫ projectiveSpaceToSpec R pDim
local notation "Twist" => negativeTwistingSheaf R pDim
local notation "FD[" a "]" => GradedModule.FD R pDim (-(a : ℤ))
local notation "Grade[" M "]" => (polynomialModuleForProj (R := R) (n := pDim) (lower := lower) M)
local notation "Hom[" f "]" => (polynomialModuleHomForProj (R := R) (n := pDim) (lower := lower) f)

variable {I : Finset (Fin (m + 1 + 1))} (k : Fin (m + 1 + 1)) (hk : k ∈ I)

local notation "U" => coordinateIntersection R pDim I

/-- On actual sections, the morphism associated to a homogeneous matrix
entry multiplies the numerator in the corresponding fraction module. -/
theorem projectiveTwistMatrixEntrySheaf_fraction_action {a b : ℕ}
    (p : ProjectiveTwistMatrixEntry R m a b) (x : (FD[a]).sec I) :
    (projectiveTwistMatrixEntrySheaf R m p).app U (negativeTwistingSectionEquivAt R pDim a k hk x) =
      negativeTwistingSectionEquivAt R pDim b k hk ((projectiveTwistMatrixEntryFractionHom p).secMap I x) := by
  rcases p with _ | ⟨e, he, p⟩
  · have hzero : (projectiveTwistMatrixEntryFractionHom
        (.zero : ProjectiveTwistMatrixEntry R m a b)).secMap I x = 0 := by
      obtain ⟨q⟩ := x
      change (projectiveTwistMatrixEntryFractionHom
        (.zero : ProjectiveTwistMatrixEntry R m a b)).secMap I (GradedModule.sec.mk (FD[a]) I q) = 0
      rw [GradedModule.Hom.secMap_mk, GradedModule.sec_mk_eq_zero_iff]
      exact ⟨0, fun _ _ ↦ rfl, map_zero _⟩
    rw [hzero, map_zero, projectiveTwistMatrixEntrySheaf_zero]
    rfl
  · subst a
    rw [projectiveTwistMatrixEntrySheaf_polynomial_app]
    exact negativeTwistMultiplicationSections_equivAt R pDim b e p k hk x

variable {M N : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
variable (f : FiniteGradedModule.Hom M N)
variable (b : FiniteGradedModule.HomogeneousBasis M) (c : FiniteGradedModule.HomogeneousBasis N)

/-- The actual sheaf morphism defined by the homogeneous matrix of a
polynomial-linear map in finite homogeneous bases. -/
def polynomialResolutionTwistSheafMap :
    projectiveTwistSheafBiproduct R m b.degree ⟶ projectiveTwistSheafBiproduct R m c.degree :=
  projectiveTwistSheafMatrixMap R m b.degree c.degree (polynomialResolutionTwistEntry f b c)

/-- Taking sections commutes with finite biproducts of the native twists,
with scalars restricted to the original coefficient ring. -/
def negativeTwistBiproductSectionCoords {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    sectionModuleOverBase (B) (projectiveTwistSheafBiproduct R m d) U ≃ₗ[R]
      (∀ i, sectionModuleOverBase (B) (Twist (d i)) U) where
  toAddEquiv := (finiteSheafSectionsEquiv (fun i ↦ Twist (d i)) U).toAddEquiv
  map_smul' a x := by
    let z : Γ(projectiveTwistSheafBiproduct R m d, U) := x
    change finiteSheafSectionsEquiv (fun i ↦ Twist (d i)) U
        (((B).constToPresheaf.app (op U)).hom a • z) =
      ((B).constToPresheaf.app (op U)).hom a • finiteSheafSectionsEquiv (fun i ↦ Twist (d i)) U z
    exact (finiteSheafSectionsEquiv (fun i ↦ Twist (d i)) U).map_smul _ z

/-- The fraction sections of a free resolution term are the sections of the
actual finite biproduct of negative twists, in its given homogeneous basis. -/
def polynomialResolutionTwistSectionEquiv :
    (Grade[M]).sec I ≃ₗ[R] sectionModuleOverBase (B) (projectiveTwistSheafBiproduct R m b.degree) U :=
  (projectiveHomogeneousBasisFractionEquiv b I).trans
    ((LinearEquiv.piCongrRight (fun i ↦ negativeTwistingSectionEquivAt R pDim (b.degree i) k hk)).trans
      (negativeTwistBiproductSectionCoords b.degree).symm)

@[simp]
theorem polynomialResolutionTwistSectionEquiv_coord (x : (Grade[M]).sec I) (i : Fin b.rank) :
    finiteSheafSectionsEquiv (fun j ↦ Twist (b.degree j)) U
        (polynomialResolutionTwistSectionEquiv k hk b x) i =
      negativeTwistingSectionEquivAt R pDim (b.degree i) k hk
        (projectiveHomogeneousBasisFractionEquiv b I x i) := by
  let e := negativeTwistBiproductSectionCoords (R := R) (m := m) (I := I) b.degree
  let z : ∀ i, sectionModuleOverBase (B) (Twist (b.degree i)) U := fun j ↦
    negativeTwistingSectionEquivAt R pDim (b.degree j) k hk (projectiveHomogeneousBasisFractionEquiv b I x j)
  change e (e.symm z) i = z i
  exact congrFun (e.apply_symm_apply z) i

/-- On any nonempty coordinate intersection, the actual matrix of twist
multiplications is the original polynomial homomorphism on fractions. -/
theorem polynomialResolutionTwistSheafMap_fraction_action (x : (Grade[M]).sec I) :
    (polynomialResolutionTwistSheafMap f b c).app U
      (polynomialResolutionTwistSectionEquiv k hk b x) =
      polynomialResolutionTwistSectionEquiv k hk c ((Hom[f]).secMap I x) := by
  apply (finiteSheafSectionsEquiv (fun j ↦ Twist (c.degree j)) U).injective
  funext j
  rw [polynomialResolutionTwistSheafMap, projectiveTwistSheafMatrixMap_app,
    polynomialResolutionTwistSectionEquiv_coord, polynomialResolutionTwistMatrix_fraction_action f b c I x j]
  simp_rw [map_sum, polynomialResolutionTwistSectionEquiv_coord,
    projectiveTwistMatrixEntrySheaf_fraction_action]

end QtSelection.Geometry.Canonical.ProjectiveSpace
