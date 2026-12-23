module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Determinants of distinct field evaluations

Evaluation at finitely many distinct rational points surjects onto the
product of their residue fields by the Chinese remainder theorem. When the
number of points is the rank of the algebra, the evaluation determinant
in any basis is therefore nonzero.
-/

@[expose] public section

namespace QtSelection.Geometry.DeterminantLaw

open Function
open scoped TensorProduct

section FieldAlgebra

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype ι]

/-- Evaluation at distinct rational points is onto the product of the residue fields. -/
theorem fieldPointProduct_surjective (g : ι → A →ₐ[K] K) (hg : Injective g) :
    Surjective (fun a i ↦ g i a) := by
  let I : ι → Ideal A := fun i ↦ RingHom.ker (g i)
  have hI : Injective I := by
    intro i j e
    apply hg
    ext a
    have ha : a - algebraMap K A (g j a) ∈ I j := by
      simp [I, RingHom.mem_ker]
    have hb : a - algebraMap K A (g j a) ∈ I i := e.symm ▸ ha
    simpa [I, RingHom.mem_ker, sub_eq_zero] using hb
  let m (i : ι) : MaximalSpectrum A :=
    ⟨I i, RingHom.ker_isMaximal_of_surjective (g i) fun t ↦ ⟨algebraMap K A t, by simp⟩⟩
  have hcoprime : Pairwise (IsCoprime on I) := by
    intro i j hij
    exact MaximalSpectrum.isCoprime_of_ne (I := m i) (J := m j)
      (fun e ↦ hij (hI (congrArg MaximalSpectrum.asIdeal e)))
  intro y
  obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective hcoprime
    (fun i ↦ Ideal.Quotient.mk (I i) (algebraMap K A (y i)))
  refine ⟨a, funext fun i ↦ ?_⟩
  have h : a - algebraMap K A (y i) ∈ I i := Ideal.Quotient.eq.mp (ha i)
  simpa [I, RingHom.mem_ker, sub_eq_zero] using h

/-- When the points are as numerous as the basis vectors, their evaluation
matrix is nonsingular exactly when the points are distinct. -/
theorem det_fieldPointEvaluation_ne_zero_iff [DecidableEq ι]
    (b : Module.Basis ι K A) (g : ι → A →ₐ[K] K) :
    (Matrix.of (fun i j ↦ g i (b j))).det ≠ 0 ↔ Injective g := by
  let M : Matrix ι ι K := Matrix.of (fun i j ↦ g i (b j))
  constructor
  · intro h i j e
    by_contra hij
    apply h
    exact Matrix.det_zero_of_row_eq hij (by funext k; simp [e])
  · intro hg
    have hM : Surjective M.mulVec := by
      intro y
      obtain ⟨a, ha⟩ := fieldPointProduct_surjective g hg y
      refine ⟨fun j ↦ b.repr a j, funext fun i ↦ ?_⟩
      change (∑ j, g i (b j) * b.repr a j) = y i
      calc
        _ = g i (∑ j, b.repr a j • b j) := by
          simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
        _ = y i := by rw [b.sum_repr]; exact congrFun ha i
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp hM))

end FieldAlgebra

/-- For a finite free algebra over a base ring, specialization into a field
has nonzero evaluation determinant precisely at distinct points. -/
theorem det_fieldPointEvaluation_ne_zero_iff_baseChange {R K A ι : Type*} [CommRing R] [Field K]
    [CommRing A] [Algebra R K] [Algebra R A] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (g : ι → A →ₐ[R] K) :
    (Matrix.of (fun i j ↦ g i (b j))).det ≠ 0 ↔ Injective g := by
  let gK (i : ι) : K ⊗[R] A →ₐ[K] K :=
    Algebra.TensorProduct.lift (AlgHom.id K K) (g i) (fun _ _ ↦ Commute.all _ _)
  have hrestrict {i j : ι} (h : gK i = gK j) : g i = g j := by
    apply AlgHom.ext
    intro a
    simpa only [gK, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, one_mul] using
      DFunLike.congr_fun h ((1 : K) ⊗ₜ[R] a)
  have hmat : (Matrix.of (fun i j ↦ g i (b j)) : Matrix ι ι K) =
      Matrix.of (fun i j ↦ gK i ((b.baseChange K) j)) := by
    ext i j
    simp only [Matrix.of_apply, Module.Basis.baseChange_apply, gK, Algebra.TensorProduct.lift_tmul,
      AlgHom.id_apply, one_mul]
  rw [hmat, det_fieldPointEvaluation_ne_zero_iff]
  exact ⟨fun hg i j h ↦ hg (by simp only [gK, h]), fun hg i j h ↦ hg (hrestrict h)⟩

end QtSelection.Geometry.DeterminantLaw
