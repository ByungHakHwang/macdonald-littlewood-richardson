import QtSelection.Geometry.Canonical.PolynomialResolutionBasis
import QtSelection.Geometry.Canonical.ProjectiveTwistSheafMatrices

/-!
# The actual twist matrix of a graded polynomial map
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite ProjSpaceCech
open AlgebraicGeometry.ProjSpace

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {m lower : ℕ}

local notation "pDim" => (m + 1)
local notation "A" => MvPolynomial (Fin (m + 1 + 1)) R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R
local notation "FD[" a "]" => GradedModule.FD R pDim (-(a : ℤ))
local notation "Grade[" M "]" => (polynomialModuleForProj (R := R) (n := pDim) (lower := lower) M)
local notation "Hom[" f "]" => (polynomialModuleHomForProj (R := R) (n := pDim) (lower := lower) f)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree-preserving map of fraction modules for a single homogeneous
polynomial matrix entry. -/
def projectiveTwistMatrixEntryFractionHom {a b : ℕ} (p : ProjectiveTwistMatrixEntry R m a b) :
    GradedModule.Hom (FD[a]) (FD[b]) := by
  rcases p with _ | ⟨e, he, p⟩
  · exact ⟨0, fun _ _ _ ↦ Submodule.zero_mem _, fun _ ↦ by simp⟩
  · subst a
    exact negativeTwistPolynomialHom R pDim b e p

@[simp]
theorem projectiveTwistMatrixEntryFractionHom_zero_apply {a b : ℕ} (x : A) :
    (projectiveTwistMatrixEntryFractionHom (.zero : ProjectiveTwistMatrixEntry R m a b)).toLinearMap x = 0 := rfl

@[simp]
theorem projectiveTwistMatrixEntryFractionHom_polynomial_apply {a b : ℕ}
    (e : ℕ) (h : a = b + e) (p : 𝒜 e) (x : A) :
    (projectiveTwistMatrixEntryFractionHom (.polynomial e h p)).toLinearMap x = (p : A) * x := by
  subst a
  rfl

variable {M N : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
variable (f : FiniteGradedModule.Hom M N)
variable (b : FiniteGradedModule.HomogeneousBasis M) (c : FiniteGradedModule.HomogeneousBasis N)

local notation "matrix" => LinearMap.toMatrix b.basis c.basis f.toLinearMap

/-- A native polynomial map expressed in homogeneous bases gives the entries
of the twist matrix acting on its projective sheaf. -/
def polynomialResolutionTwistEntry (j : Fin c.rank) (i : Fin b.rank) :
    ProjectiveTwistMatrixEntry R m (b.degree i) (c.degree j) := by
  by_cases h : c.degree j ≤ b.degree i
  · refine .polynomial (b.degree i - c.degree j) (by omega) ⟨matrix j i, ?_⟩
    have hp := f.matrix_entry_mem b c i j
    rwa [ite_eq_left h] at hp
  · exact .zero

@[simp]
theorem polynomialResolutionTwistEntry_fraction_apply (j : Fin c.rank) (i : Fin b.rank) (x : A) :
    (projectiveTwistMatrixEntryFractionHom (polynomialResolutionTwistEntry f b c j i)).toLinearMap x =
      matrix j i * x := by
  unfold polynomialResolutionTwistEntry
  split
  next => exact projectiveTwistMatrixEntryFractionHom_polynomial_apply _ _ _ _
  next h =>
    have hp := f.matrix_entry_mem b c i j
    rw [ite_eq_right h, AddSubmonoid.mem_bot] at hp
    rw [projectiveTwistMatrixEntryFractionHom_zero_apply, hp, zero_mul]

private theorem coordinates_of_polynomialHom (x : M.obj) (j : Fin c.rank) :
    c.basis.equivFun (f.toLinearMap x) j = ∑ i, matrix j i * b.basis.equivFun x i := by
  calc
    _ = c.basis.equivFun (f.toLinearMap (∑ i, b.basis.equivFun x i • b.basis i)) j :=
      congrArg (fun y ↦ c.basis.equivFun (f.toLinearMap y) j) (b.basis.sum_equivFun x).symm
    _ = _ := by
      simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _

/-- The localized matrix action on the finite family of shifted fraction
modules agrees with the original polynomial map on every numerator. -/
theorem polynomialResolutionTwistMatrix_fraction_action (I : Finset (Fin (m + 1 + 1)))
    (x : (Grade[M]).sec I) (j : Fin c.rank) :
    projectiveHomogeneousBasisFractionEquiv c I ((Hom[f]).secMap I x) j =
      ∑ i, (projectiveTwistMatrixEntryFractionHom (polynomialResolutionTwistEntry f b c j i)).secMap I
        (projectiveHomogeneousBasisFractionEquiv b I x i) := by
  obtain ⟨q⟩ := x
  let rep := GradedModule.sec.mk (Grade[M]) I q
  change projectiveHomogeneousBasisFractionEquiv c I ((Hom[f]).secMap I rep) j = _
  let Q := FD[c.degree j]
  let d : ℤ := ∑ t, (q.denExp t : ℤ)
  let u (i : Fin b.rank) : (FD[b.degree i]).grade d :=
    ⟨b.basis.equivFun q.num i,
      (projectiveHomogeneousBasisToCoefficients b).mem_grade _ _ q.hnum i (Set.mem_univ i)⟩
  let v (i : Fin b.rank) : Q.grade d :=
    (projectiveTwistMatrixEntryFractionHom (polynomialResolutionTwistEntry f b c j i)).gradeMap d (u i)
  have hVec : (∑ i, v i : Q.grade d).val = c.basis.equivFun (f.toLinearMap q.num) j := by
    change (Q.grade d).subtype (∑ i, v i) = _
    rw [map_sum]
    simp only [Submodule.subtype_apply, v, GradedModule.Hom.coe_gradeMap_apply,
      polynomialResolutionTwistEntry_fraction_apply, u]
    exact (coordinates_of_polynomialHom f b c q.num j).symm
  let T := GradedModule.secMkAt Q I q.denExp q.hden
  have hRight (i : Fin b.rank) :
      (projectiveTwistMatrixEntryFractionHom (polynomialResolutionTwistEntry f b c j i)).secMap I
        (projectiveHomogeneousBasisFractionEquiv b I rep i) = T (v i) := by
    change (projectiveTwistMatrixEntryFractionHom (polynomialResolutionTwistEntry f b c j i)).secMap I
      (projectiveHomogeneousBasisFractionEquiv b I (GradedModule.sec.mk (Grade[M]) I q) i) = _
    rw [projectiveHomogeneousBasisFractionEquiv_mk, GradedModule.Hom.secMap_mk]
    rfl
  change projectiveHomogeneousBasisFractionEquiv c I ((Hom[f]).secMap I rep) j =
    ∑ i, (projectiveTwistMatrixEntryFractionHom (polynomialResolutionTwistEntry f b c j i)).secMap I
      (projectiveHomogeneousBasisFractionEquiv b I rep i)
  simp_rw [hRight]
  rw [← map_sum]
  change projectiveHomogeneousBasisFractionEquiv c I ((Hom[f]).secMap I (GradedModule.sec.mk (Grade[M]) I q)) j = _
  rw [GradedModule.Hom.secMap_mk, projectiveHomogeneousBasisFractionEquiv_mk]
  let w : Q.grade d :=
    ⟨c.basis.equivFun ((Hom[f]).toLinearMap q.num) j,
      (projectiveHomogeneousBasisToCoefficients c).mem_grade _ _
        ((Hom[f]).mem_grade _ q.num q.hnum) j (Set.mem_univ j)⟩
  change T w = T (∑ i, v i)
  exact congrArg T (Subtype.ext hVec.symm)

end QtSelection.Geometry.Canonical.ProjectiveSpace
