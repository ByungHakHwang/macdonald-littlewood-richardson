import QtSelection.Geometry.Canonical.PolynomialResolutionGrading
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Upstream.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafHomogeneousRatios

/-!
# Polynomial fractions on standard projective charts
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory ProjSpaceCech
open QtSelection.Algebra

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra GradedModule.acg GradedModule.modR

variable {R : Type u} [CommRing R] {n lower : ℕ}

local notation "I" => Fin (n + 1)
local notation "A" => MvPolynomial I R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R

/-- The total degree of the denominator `X i ^ d` is `d`. -/
theorem projectiveSingletonDenominatorDegree (i : I) (d : ℕ) :
    (∑ j : I, ((Pi.single i d : I → ℕ) j : ℤ)) = d := by
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans ?_
  · rw [Pi.single_eq_of_ne hj, Nat.cast_zero]
  · rw [Pi.single_eq_same]

variable (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (n + 1))) lower)

local notation "G" => polynomialModuleForProj (n := n) M

/-- The degree-zero fraction with homogeneous numerator `x` and denominator `X i ^ d`. -/
def polynomialModuleSingletonFraction (i : I) {d : ℕ} (x : M.obj) (hx : x ∈ M.grade d) :
    (G).Frac {i} where
  denExp := Pi.single i d
  hden := by
    intro j hj
    rw [Pi.single_eq_of_ne (by simpa only [Finset.mem_singleton] using hj)]
  num := x
  hnum := by
    rw [projectiveSingletonDenominatorDegree i d]
    exact (mem_polynomialModuleForProj_grade_natCast M d x).mpr hx

@[simp]
theorem polynomialModuleSingletonFraction_denominator_degree (i : I) {d : ℕ} (x : M.obj)
    (hx : x ∈ M.grade d) :
    (∑ j : I, ((polynomialModuleSingletonFraction M i x hx).denExp j : ℤ)) = d :=
  projectiveSingletonDenominatorDegree i d

/-- The numerator of a polynomial fraction belongs to the natural degree of its denominator. -/
theorem polynomialModuleFraction_num_mem_grade {J : Finset I} (q : (G).Frac J) :
    q.num ∈ M.grade (∑ j, q.denExp j) := by
  apply (mem_polynomialModuleForProj_grade_natCast M _ q.num).mp
  rw [Nat.cast_sum]
  exact q.hnum

local instance : Module A (G).M :=
  show Module A M.obj from inferInstance

/-- Iterating the coordinate operator amounts to multiplication by its polynomial power. -/
theorem polynomialModuleCoordinate_pow_apply (i : I) (k : ℕ) (x : (G).M) :
    ((G).xMul i ^ k) x = (MvPolynomial.X i : A) ^ k • x := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, one_smul]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]
    rfl

/-- Every regular function on a standard chart is an actual homogeneous polynomial ratio. -/
theorem exists_projectiveHomogeneousRatioSection (i : I) (a : Γ(projectiveSpace R n, standardOpen R n i)) :
    ∃ (e : ℕ) (p : 𝒜 e), homogeneousRatioSection R n e p i = a := by
  let e := Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X i) (X_mem_one R n i) one_pos
  obtain ⟨d, p, hp, h⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (X_mem_one R n i) (e.inv a)
  refine ⟨d, ⟨p, by simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using hp⟩, ?_⟩
  change e.hom (HomogeneousLocalization.Away.mk 𝒜 (X_mem_one R n i) d p hp) = a
  rw [h]
  exact Iso.inv_hom_id_apply e a

end QtSelection.Geometry.Canonical.ProjectiveSpace
