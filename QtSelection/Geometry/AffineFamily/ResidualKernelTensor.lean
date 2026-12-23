import QtSelection.Algebra.SplitExactBaseChange
import QtSelection.Geometry.AffineFamily.ContainmentKernelBaseChange

/-!
# Extension of scalars of the kernel of a family incidence

The coefficient map on the actual quotient kernel presents extension of scalars.
The small quotient is projective, which provides the required split exactness.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily


variable {σ R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {n m : ℕ}

/-- The linear coefficient map on the coordinate quotient of an affine family. -/
def familyQuotientCoefficientMap (F : AffineFamily σ R n) :
    (MvPolynomial σ R ⧸ F.ideal) →ₗ[R]
      (MvPolynomial σ T ⧸ (F.baseChange (algebraMap R T)).ideal) :=
  ((quotientBaseChangeEquiv (S := T) F.ideal).toLinearMap.restrictScalars R).comp
    (TensorProduct.mk R T _ 1)

@[simp] theorem familyQuotientCoefficientMap_mk (F : AffineFamily σ R n)
    (p : MvPolynomial σ R) :
    familyQuotientCoefficientMap (T := T) F (Ideal.Quotient.mk F.ideal p) =
      Ideal.Quotient.mk (F.baseChange (algebraMap R T)).ideal
        (MvPolynomial.map (algebraMap R T) p) := by
  change quotientBaseChangeEquiv (S := T) F.ideal (1 ⊗ₜ[R] Ideal.Quotient.mk F.ideal p) = _
  rw [quotientBaseChangeEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, Ideal.quotientEquivAlg_mk,
    MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  rfl

variable (T) in
theorem familyQuotientCoefficientMap_isBaseChange (F : AffineFamily σ R n) :
    IsBaseChange T (familyQuotientCoefficientMap (T := T) F) :=
  IsBaseChange.of_equiv (quotientBaseChangeEquiv (S := T) F.ideal).toLinearEquiv fun _ ↦ rfl

variable (F : AffineFamily σ R n) (G : AffineFamily σ R m) (h : G.ideal ≤ F.ideal)

local notation "a" => algebraMap R T
local notation "F'" => F.baseChange a
local notation "G'" => G.baseChange a
local notation "h'" => baseChange_ideal_le F G h a
local notation "L" => containmentKernel F G h
local notation "L'" => containmentKernel F' G' h'

theorem familyQuotientCoefficientMap_containmentQuotient (x : MvPolynomial σ R ⧸ G.ideal) :
    familyQuotientCoefficientMap (T := T) F (containmentQuotient F G h x) =
      containmentQuotient F' G' h' (familyQuotientCoefficientMap (T := T) G x) := by
  have he := LinearMap.congr_fun (containmentQuotient_baseChange_comp T F G h)
    ((1 : T) ⊗ₜ[R] x)
  change containmentQuotient F' G' h' (quotientBaseChangeEquiv G.ideal (1 ⊗ₜ[R] x)) =
    quotientBaseChangeEquiv F.ideal
      ((containmentQuotient F G h).toLinearMap.baseChange T (1 ⊗ₜ[R] x)) at he
  rw [LinearMap.baseChange_tmul] at he
  exact he.symm

/-- Applying the coefficient map to the large coordinate quotient preserves the nested kernel. -/
def containmentKernelCoefficientMap : L →ₗ[R] L' :=
  ((familyQuotientCoefficientMap (T := T) G).comp (L).subtype).codRestrict
    ((L').restrictScalars R) fun x ↦ by
      change containmentQuotient F' G' h' (familyQuotientCoefficientMap (T := T) G x.val) = 0
      rw [← familyQuotientCoefficientMap_containmentQuotient F G h,
        show containmentQuotient F G h x.val = 0 from x.property, map_zero]

@[simp] theorem containmentKernelCoefficientMap_val (x : L) :
    (containmentKernelCoefficientMap (T := T) F G h x).val =
      familyQuotientCoefficientMap (T := T) G x.val :=
  rfl

theorem containmentKernelCoefficientMap_val_of_mk (x : L) (p : MvPolynomial σ R)
    (hp : x.val = Ideal.Quotient.mk G.ideal p) :
    (containmentKernelCoefficientMap (T := T) F G h x).val =
      Ideal.Quotient.mk (G').ideal (MvPolynomial.map a p) := by
  rw [containmentKernelCoefficientMap_val, hp, familyQuotientCoefficientMap_mk]

variable (T) in
/-- The actual incidence kernel commutes with arbitrary extension of scalars. -/
theorem containmentKernelCoefficientMap_isBaseChange :
    IsBaseChange T (containmentKernelCoefficientMap (T := T) F G h) := by
  let g := (containmentQuotient F G h).toLinearMap
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (containmentQuotient_surjective F G h))
  exact IsBaseChange.of_split_kernel (containmentKernelCoefficientMap (T := T) F G h)
    (familyQuotientCoefficientMap (T := T) G) (familyQuotientCoefficientMap (T := T) F)
    g (containmentQuotient F' G' h').toLinearMap
    (containmentKernelCoefficientMap_val F G h) (familyQuotientCoefficientMap_containmentQuotient F G h)
    (familyQuotientCoefficientMap_isBaseChange T G) (familyQuotientCoefficientMap_isBaseChange T F)
    rfl rfl s hs

end QtSelection.Geometry.AffineFamily
