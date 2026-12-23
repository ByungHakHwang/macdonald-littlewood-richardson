import Mathlib.Algebra.DualNumber

/-!
# Structure constants under a first-order change of basis

A basis deformed by an infinitesimal linear operator has structure constants
whose first-order terms are the coefficients of the operator's Leibniz defect.
The Gram-system lemma gives the term of a triangular orthogonal basis mutation
when the original Gram matrix is the identity at the point of specialization.
-/

namespace QtSelection.FirstOrder

open TrivSqZeroExt

section Basis

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- The first-order basis vector `x - ε T x`. -/
def deform (T : A →ₗ[K] A) (x : A) : DualNumber A :=
  inl x + inr (-T x)

/-- Regard a coefficient over the base ring as a dual number over the algebra. -/
def mapCoefficients (f : DualNumber K) : DualNumber A :=
  inl (algebraMap K A f.fst) + inr (algebraMap K A f.snd)

/-- The Leibniz defect of a linear operator on an algebra. -/
def leibnizDefect (T : A →ₗ[K] A) (x y : A) : A :=
  T x * y + x * T y - T (x * y)

/-- The coefficient of ε in a product expressed in a first-order deformed basis. -/
theorem structureConstant_derivative [DecidableEq ι]
    (indices : Finset ι) (basis : ι → A) (coord : A →ₗ[K] K)
    (j : ι) (hj : j ∈ indices)
    (hcoord : ∀ i ∈ indices, coord (basis i) = if i = j then 1 else 0)
    (T : A →ₗ[K] A) (x y : A) (f : ι → DualNumber K)
    (hf : deform T x * deform T y =
      ∑ i ∈ indices, mapCoefficients (A := A) (f i) * deform T (basis i)) :
    (f j).snd = -(coord (leibnizDefect T x y)) := by
  classical
  have hconst : x * y = ∑ i ∈ indices, (f i).fst • basis i := by
    simpa only [deform, mapCoefficients, fst_sum, fst_mul, fst_add, fst_inl, fst_inr,
      add_zero, Algebra.smul_def] using congrArg (fun z : DualNumber A => z.fst) hf
  have hd :
      -(x * T y) + -(T x * y) =
        ∑ i ∈ indices, (-(f i).fst • T (basis i) + (f i).snd • basis i) := by
    simpa only [deform, mapCoefficients, snd_sum, DualNumber.snd_mul, fst_add, fst_inl,
      fst_inr, snd_add, snd_inl, snd_inr, add_zero, zero_add, mul_neg, neg_mul,
      Algebra.smul_def, map_neg] using congrArg (fun z : DualNumber A => z.snd) hf
  have hT : ∑ i ∈ indices, (f i).fst • T (basis i) = T (x * y) := by
    rw [hconst, map_sum]
    simp only [map_smul]
  have hsum : ∑ i ∈ indices, (f i).snd • basis i = -leibnizDefect T x y := by
    simp only [neg_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib, hT] at hd
    calc
      _ = -(x * T y) + -(T x * y) - (-T (x * y)) := eq_sub_of_add_eq' hd.symm
      _ = _ := by
        unfold leibnizDefect
        abel
  have hc := congrArg coord hsum
  simp only [map_sum, map_smul, smul_eq_mul, map_neg] at hc
  rw [Finset.sum_congr rfl (fun i hi => by rw [hcoord i hi, mul_ite, mul_one, mul_zero]),
    Finset.sum_ite_eq', ite_eq_left hj] at hc
  exact hc

/-- The change-of-basis formula with the operator written as a finite weighted sum. -/
theorem structureConstant_derivative_sum {ρ : Type*} [DecidableEq ι]
    (indices : Finset ι) (basis : ι → A) (coord : A →ₗ[K] K)
    (j : ι) (hj : j ∈ indices)
    (hcoord : ∀ i ∈ indices, coord (basis i) = if i = j then 1 else 0)
    (s : Finset ρ) (w : ρ → K) (U : ρ → A →ₗ[K] A) (x y : A)
    (f : ι → DualNumber K)
    (hf : deform (∑ r ∈ s, w r • U r) x * deform (∑ r ∈ s, w r • U r) y =
      ∑ i ∈ indices, mapCoefficients (A := A) (f i) *
        deform (∑ r ∈ s, w r • U r) (basis i)) :
    (f j).snd = - ∑ r ∈ s, w r * coord (leibnizDefect (U r) x y) := by
  rw [structureConstant_derivative indices basis coord j hj hcoord _ x y f hf]
  simp only [leibnizDefect, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← smul_add, ← smul_sub,
    map_sum, map_smul, smul_eq_mul]

end Basis

end QtSelection.FirstOrder
