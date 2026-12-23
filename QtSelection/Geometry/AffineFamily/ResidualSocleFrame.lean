import QtSelection.Geometry.AffineFamily.ResidualSubline
import QtSelection.Geometry.AffineFamily.ResidualSocleCoordinates
import QtSelection.Geometry.AffineFamily.ContainmentKernelBaseChange

/-!
# Coordinates of the socle at a specified point
-/

noncomputable section

open scoped TensorProduct
open MvPolynomial LinearMap

namespace QtSelection.Geometry.AffineFamily

universe u v w

variable {K : Type u} {σ : Type v} {ι : Type w} [Field K] [Fintype ι] {n : ℕ}

section CoordinateMap

variable {R M N L : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] (b : Module.Basis ι R M) (h : M ≃ₗ[R] N) (j : N →ₗ[R] L)

/-- The coordinates of a basis, carried by an equivalence and then by a linear map. -/
def coordinateMap : (ι → R) →ₗ[R] L :=
  j.comp (h.toLinearMap.comp b.equivFun.symm.toLinearMap)

theorem coordinateMap_injective (hj : Function.Injective j) : Function.Injective (coordinateMap b h j) :=
  hj.comp (h.injective.comp b.equivFun.symm.injective)

theorem coordinateMap_range : LinearMap.range (coordinateMap b h j) = LinearMap.range j := by
  rw [coordinateMap, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.range, Submodule.map_top]

theorem coordinateMap_apply (x : ι → R) : coordinateMap b h j x = ∑ i, x i • j (h (b i)) := by
  simp [coordinateMap, Module.Basis.equivFun_symm_apply]

end CoordinateMap

section Frame

set_option quotPrecheck false
set_option hygiene false
local notation "P" => MvPolynomial σ K
local notation "A" => P ⧸ G.ideal
local notation "G_R" => G.baseChange (algebraMap K R)
local notation "A_R" => MvPolynomial σ R ⧸ (AffineFamily.ideal G_R)
set_option hygiene true

variable [Finite σ]

variable (G : AffineFamily σ K (n + 1)) (c : σ → K)

variable (b : Module.Basis ι K (residualPointSocle G c)) (R : Type u) [CommRing R] [Algebra K R]

/-- The basis coordinates of the supported socle embed into the larger
quotient after arbitrary extension of scalars. -/
def fixedResidualSocleCoordinates : (ι → R) →ₗ[R] A_R :=
  coordinateMap (b.baseChange R) (residualPointSocleBaseChangeEquiv (T := R) G c)
    (Submodule.subtype (residualPointSocle G_R (fun j ↦ algebraMap K R (c j))))

theorem fixedResidualSocleCoordinates_injective :
    Function.Injective (fixedResidualSocleCoordinates G c b R) :=
  coordinateMap_injective _ _ _ (Submodule.subtype_injective _)

theorem fixedResidualSocleCoordinates_range :
    LinearMap.range (fixedResidualSocleCoordinates G c b R) =
      residualPointSocle G_R (fun j ↦ (algebraMap K R) (c j)) :=
  (coordinateMap_range _ _ _).trans (Submodule.range_subtype _)

theorem fixedResidualSocleCoordinates_apply_eq_sum (x : ι → R) :
    fixedResidualSocleCoordinates G c b R x = ∑ i, x i •
      quotientBaseChangeEquiv (S := R) G.ideal (1 ⊗ₜ[K] (b i : A)) := by
  refine (coordinateMap_apply _ _ _ x).trans (Finset.sum_congr rfl fun i _ ↦ congrArg (x i • ·) ?_)
  rw [Module.Basis.baseChange_apply, Submodule.subtype_apply, residualPointSocleBaseChangeEquiv_tmul]

end Frame

variable (G : AffineFamily σ K (n + 1))
variable {R T : Type u} [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
  [Algebra R T] [IsScalarTower K R T]

local notation "G_R" => G.baseChange (algebraMap K R)

/-- The two-step coefficient extension of an embedded family equals the
one-step extension. -/
theorem fixedFamilyBaseChangeTower_eq :
    (G_R).baseChange (algebraMap R T) = G.baseChange (algebraMap K T) := by
  rw [AffineFamily.baseChange_comp, ← IsScalarTower.algebraMap_eq K R T]

/-- Coordinate algebras of the two coefficient extensions are identified
by the canonical equality of their ambient ideals. -/
def fixedFamilyBaseChangeTowerQuotientEquiv :
    (MvPolynomial σ T ⧸ ((G_R).baseChange (algebraMap R T)).ideal) ≃ₐ[T]
      (MvPolynomial σ T ⧸ (G.baseChange (algebraMap K T)).ideal) :=
  Ideal.quotientEquivAlgOfEq T (congrArg AffineFamily.ideal (fixedFamilyBaseChangeTower_eq G))

local notation "A_R" => MvPolynomial σ R ⧸ (AffineFamily.ideal G_R)
local notation "A" => MvPolynomial σ K ⧸ G.ideal

private theorem familyQuotientBaseChange_one_tmul_mk
    {F : AffineFamily σ R (n + 1)} (f : MvPolynomial σ R) :
    quotientBaseChangeEquiv (S := T) F.ideal (1 ⊗ₜ[R] Ideal.Quotient.mk F.ideal f) =
      Ideal.Quotient.mk (F.baseChange (algebraMap R T)).ideal
        (MvPolynomial.map (algebraMap R T) f) :=
  quotientBaseChangeEquiv_one_tmul_mk F.ideal f

variable [Finite σ] (c : σ → K) (b : Module.Basis ι K (residualPointSocle G c))

set_option backward.isDefEq.respectTransparency false in
theorem fixedResidualSocleCoordinates_baseChange (x : ι → R) :
    fixedFamilyBaseChangeTowerQuotientEquiv G
      (quotientBaseChangeEquiv (S := T) (G_R).ideal
        (1 ⊗ₜ[R] fixedResidualSocleCoordinates G c b R x)) =
      fixedResidualSocleCoordinates G c b T (fun j ↦ algebraMap R T (x j)) := by
  rw [fixedResidualSocleCoordinates_apply_eq_sum, fixedResidualSocleCoordinates_apply_eq_sum,
    TensorProduct.tmul_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have htmul (a : R) (z : A_R) :
      ((1 : T) ⊗ₜ[R] (a • z)) = (algebraMap R T a) • ((1 : T) ⊗ₜ[R] z) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [htmul, map_smul, map_smul]
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (b i : A)
  rw [← hq, familyQuotientBaseChange_one_tmul_mk, familyQuotientBaseChange_one_tmul_mk,
    familyQuotientBaseChange_one_tmul_mk, fixedFamilyBaseChangeTowerQuotientEquiv,
    Ideal.quotientEquivAlgOfEq_mk, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq K R T]

end QtSelection.Geometry.AffineFamily
