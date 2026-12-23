import QtSelection.Algebra.FiniteGradedFreeResolution
import QtSelection.Algebra.HomogeneousPolynomialGrading
import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule

/-!
# The projective fraction grading of polynomial modules

The finite graded resolutions over the ordinary polynomial ring induce
integer-graded polynomial modules in the coordinate fraction construction.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory ProjSpaceCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

variable {R : Type u} [CommRing R] {n lower : ℕ}

local notation "A" => MvPolynomial (Fin (n + 1)) R
local notation "gradeA" => polynomialHomogeneousGrade R (Fin (n + 1))
local notation "X" => (MvPolynomial.X : Fin (n + 1) → A)

/-- The coefficient-ring action on an ordinary graded polynomial module. -/
abbrev polynomialModuleOverCoefficients (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (n + 1))) lower) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (MvPolynomial.C : R →+* A)).obj M.obj

variable (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (n + 1))) lower)

private theorem smul_polynomialModuleDegree_mem (d : ℕ) (c : R) (x : M.obj)
    (hx : x ∈ M.grade d) : (MvPolynomial.C c : A) • x ∈ M.grade d := by
  have hc : (MvPolynomial.C c : A) ∈ gradeA 0 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_C (Fin (n + 1)) c)
  have hh : (MvPolynomial.C c : A) • x ∈ M.grade (0 + d) := M.gradedSMul.smul_mem hc hx
  rw [Nat.zero_add] at hh
  exact hh

/-- The natural degree piece of a graded polynomial module, considered as
an `R`-submodule. -/
def polynomialModuleDegree (d : ℕ) : Submodule R (polynomialModuleOverCoefficients (R := R) (n := n) (lower := lower) M) where
  toAddSubmonoid := M.grade d
  smul_mem' c := fun {x} hx ↦ smul_polynomialModuleDegree_mem (R := R) (n := n) (lower := lower) M d c x hx

/-- The natural grading extended to integer degrees by zero on the negative pieces. -/
def polynomialModuleIntDegree : ℤ → Submodule R (polynomialModuleOverCoefficients (R := R) (n := n) (lower := lower) M)
  | .ofNat d => polynomialModuleDegree (R := R) (n := n) (lower := lower) M d
  | .negSucc _ => ⊥

/-- Multiplication by a coordinate, over the coefficient ring. -/
def polynomialModuleCoordinate (j : Fin (n + 1)) : polynomialModuleOverCoefficients (R := R) (n := n) (lower := lower) M →ₗ[R] polynomialModuleOverCoefficients (R := R) (n := n) (lower := lower) M where
  toFun := fun (x : polynomialModuleOverCoefficients (R := R) (n := n) (lower := lower) M) ↦ (X j) • (x : M.obj)
  map_add' := by
    intro x y
    exact smul_add (X j) x y
  map_smul' := by
    intro c x
    change (X j) • ((MvPolynomial.C c : A) • (x : M.obj)) =
      (MvPolynomial.C c : A) • ((X j) • (x : M.obj))
    rw [smul_smul, smul_smul, mul_comm (X j) (MvPolynomial.C c : A)]

/-- The same graded polynomial module in the NYLL coordinate fraction model. -/
def polynomialModuleForProj : GradedModule R n where
  M := polynomialModuleOverCoefficients (R := R) (n := n) (lower := lower) M
  grade := polynomialModuleIntDegree (R := R) (n := n) (lower := lower) M
  xMul := polynomialModuleCoordinate (R := R) (n := n) (lower := lower) M
  xMul_mem_grade j d x hx := by
    cases d with
    | ofNat d =>
      have hX : X j ∈ gradeA 1 :=
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X R j)
      change (X j) • (x : M.obj) ∈ M.grade (d + 1)
      have hx' : (x : M.obj) ∈ M.grade d := hx
      have hs : (X j) • (x : M.obj) ∈ M.grade (1 + d) := M.gradedSMul.smul_mem hX hx'
      exact (Nat.add_comm 1 d) ▸ hs
    | negSucc d =>
      change x ∈ (⊥ : Submodule R (polynomialModuleOverCoefficients (R := R) (n := n) (lower := lower) M)) at hx
      obtain rfl := (Submodule.mem_bot R).mp hx
      rw [map_zero]
      exact (polynomialModuleIntDegree (R := R) (n := n) (lower := lower) M (Int.negSucc d + 1)).zero_mem
  xMul_comm j k := by
    ext x
    change (X j) • ((X k) • (x : M.obj)) = (X k) • ((X j) • (x : M.obj))
    rw [smul_smul, smul_smul, mul_comm (X j) (X k)]

@[simp]
theorem mem_polynomialModuleForProj_grade_natCast (d : ℕ) (x : M.obj) :
    x ∈ (polynomialModuleForProj (R := R) (n := n) (lower := lower) M).grade (d : ℤ) ↔ x ∈ M.grade d := Iff.rfl

@[simp]
theorem mem_polynomialModuleForProj_grade_negSucc (d : ℕ) (x : M.obj) :
    x ∈ (polynomialModuleForProj (R := R) (n := n) (lower := lower) M).grade (.negSucc d) ↔ x = 0 :=
  Submodule.mem_bot R (M := polynomialModuleOverCoefficients (R := R) (n := n) (lower := lower) M)

variable {M} {N : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (n + 1))) lower}

/-- A degree-preserving polynomial-linear map induces the original linear
map on projective coordinate fractions. -/
def polynomialModuleHomForProj (f : FiniteGradedModule.Hom M N) :
    GradedModule.Hom (polynomialModuleForProj (R := R) (n := n) (lower := lower) M) (polynomialModuleForProj (R := R) (n := n) (lower := lower) N) where
  toLinearMap := ((ModuleCat.restrictScalars (MvPolynomial.C : R →+* A)).map f.morphism).hom
  mem_grade d x hx := by
    cases d with
    | ofNat d => exact f.map_mem_grade d x hx
    | negSucc d =>
      change x ∈ (⊥ : Submodule R (polynomialModuleOverCoefficients (R := R) (n := n) (lower := lower) M)) at hx
      have h := (Submodule.mem_bot R).mp hx
      change f.toLinearMap x ∈ (⊥ : Submodule R (polynomialModuleOverCoefficients (R := R) (n := n) (lower := lower) N))
      rw [h, map_zero]
      exact zero_mem _
  xMul_comm j := by
    ext x
    exact f.toLinearMap.map_smul (X j) x

@[simp]
theorem polynomialModuleHomForProj_apply (f : FiniteGradedModule.Hom M N) (x : M.obj) :
    (polynomialModuleHomForProj f).toLinearMap x = f.toLinearMap x := rfl

end QtSelection.Geometry.Canonical.ProjectiveSpace
