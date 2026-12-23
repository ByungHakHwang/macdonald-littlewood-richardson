import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The top standard Čech quotient for a projective twist

Degree-d Laurent monomials form the basis of the last term of the
standard Čech complex. The boundary from the face omitting coordinate
`i` contains precisely the permitted monomials with nonnegative
exponent at `i`. The top quotient therefore retains exactly those
monomials with strictly negative exponents in every coordinate.
-/

noncomputable section

open Finset Finsupp

namespace QtSelection.Geometry.Canonical.ProjectiveCech

variable (R : Type*) [CommRing R] (m : ℕ) (d : ℤ)

/-- Exponent vectors of homogeneous Laurent monomials of the indicated degree. -/
abbrev LaurentExponent := {a : Fin m → ℤ // ∑ i, a i = d}

/-- The exponents permitted on the face where coordinate `i` stays uninverted. -/
abbrev FaceExponent (i : Fin m) := {a : LaurentExponent m d // 0 ≤ a.val i}

/-- The all-negative monomials remaining in the top quotient. -/
abbrev NegativeExponent := {a : LaurentExponent m d // ∀ i, a.val i < 0}

/-- Degree-d Laurent monomials on the intersection of all standard opens. -/
abbrev LaurentTerm := LaurentExponent m d →₀ R

/-- Standard top Čech differential, with each face missing one coordinate. -/
def topBoundary : ((i : Fin m) → FaceExponent m d i →₀ R) →ₗ[R] LaurentTerm R m d :=
  ∑ i : Fin m, ((-1 : ℤ) ^ i.val) •
    ((Finsupp.lmapDomain R R (Subtype.val : FaceExponent m d i → LaurentExponent m d)).comp
      (LinearMap.proj i))

/-- Keep only the coefficients of all-negative monomials. -/
def negativeCoefficients : LaurentTerm R m d →ₗ[R] NegativeExponent m d →₀ R :=
  Finsupp.lcomapDomain (Subtype.val : NegativeExponent m d → LaurentExponent m d)
    Subtype.val_injective

@[simp]
theorem negativeCoefficients_apply (f : LaurentTerm R m d) (a : NegativeExponent m d) :
    negativeCoefficients R m d f a = f a.val := rfl

private theorem negativeCoefficients_surjective : Function.Surjective (negativeCoefficients R m d) :=
  (Finsupp.leftInverse_lcomapDomain_mapDomain (R := R) (M := R)
    (Subtype.val : NegativeExponent m d → LaurentExponent m d) Subtype.val_injective).surjective

private theorem single_mem_range_topBoundary (a : LaurentExponent m d) (i : Fin m)
    (hi : 0 ≤ a.val i) (r : R) : Finsupp.single a r ∈ LinearMap.range (topBoundary R m d) := by
  classical
  let b : FaceExponent m d i := ⟨a, hi⟩
  let s := (-1 : ℤ) ^ i.val
  let v : (j : Fin m) → FaceExponent m d j →₀ R := Pi.single i (Finsupp.single b (s • r))
  refine ⟨v, ?_⟩
  simp only [topBoundary, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · rw [show v i = Finsupp.single b (s • r) from Pi.single_eq_same _ _,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single]
    change Finsupp.single a (s • (s • r)) = Finsupp.single a r
    rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  · intro j _ hj
    rw [show v j = 0 from Pi.single_eq_of_ne hj _, map_zero, smul_zero]
  · simp

/-- The last boundaries are exactly the Laurent sums with zero coefficients
at all exponents that are negative in every coordinate. -/
theorem range_topBoundary : LinearMap.range (topBoundary R m d) =
    LinearMap.ker (negativeCoefficients R m d) := by
  classical
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext a
    simp only [negativeCoefficients_apply, topBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.lmapDomain_apply, Finsupp.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finsupp.mapDomain_of_notMem_range, smul_zero]
    rintro ⟨b, hb⟩
    exact (not_le_of_gt (a.property i)) (hb ▸ b.property)
  · intro f hf
    have hcoef (a : NegativeExponent m d) : f a.val = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp hf) a
    rw [← f.sum_single]
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨i, hi⟩ : ∃ i, 0 ≤ a.val i := by
      by_contra h
      push Not at h
      exact (Finsupp.mem_support_iff.mp ha) (hcoef ⟨a, h⟩)
    exact single_mem_range_topBoundary R m d a i hi (f a)

/-- The explicit quotient of the last standard Čech term by its
boundaries. For at least two coordinates this is the positive top
degree of the Laurent model. -/
abbrev TopQuotient := LaurentTerm R m d ⧸ LinearMap.range (topBoundary R m d)

/-- The top quotient has a basis indexed by the all-negative monomials. -/
def topQuotientEquivNegative : TopQuotient R m d ≃ₗ[R] NegativeExponent m d →₀ R :=
  (Submodule.quotEquivOfEq _ _ (range_topBoundary R m d)).trans
    ((negativeCoefficients R m d).quotKerEquivOfSurjective (negativeCoefficients_surjective R m d))

@[simp]
theorem topQuotientEquivNegative_mk (v : LaurentTerm R m d) (a : NegativeExponent m d) :
    topQuotientEquivNegative R m d (Submodule.Quotient.mk v) a = v a.val := by
  rw [topQuotientEquivNegative, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, negativeCoefficients_apply]

end QtSelection.Geometry.Canonical.ProjectiveCech
