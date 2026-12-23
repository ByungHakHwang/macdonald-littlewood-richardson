import QtSelection.Geometry.Column.CurvilinearOperators
import QtSelection.Geometry.Column.SplittingTower

/-!
# Eliminating the coefficients in a generic ordered splitting algebra

The generic monic polynomial and its ordered linear factors have independent
coefficient and root variables before imposing their matching coefficients.
Solving those relations for the coefficient variables leaves the polynomial
ring in the ordered roots. The underlying coefficient algebra map sends
each variable to the corresponding signed elementary symmetric polynomial.
-/

noncomputable section

open Polynomial
open scoped Polynomial

namespace QtSelection.Geometry.Column

/-- A lower coefficient of the monic curvilinear relation is the specified coefficient. -/
theorem curvilinearMonicPolynomial_coeff {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (i : Fin n) : (curvilinearMonicPolynomial R a).coeff i = a i := by
  simp only [curvilinearMonicPolynomial, curvilinearPolynomial, coeff_add, coeff_X_pow,
    ite_eq_right i.isLt.ne, zero_add, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun h ↦ hj (Fin.ext h.symm))
  · simp

/-- A monic product of ordered linear factors is reconstructed from its lower coefficients. -/
theorem curvilinearMonic_coeff_splittingProduct {A : Type*} [CommRing A]
    {n : ℕ} (y : Fin n → A) :
    curvilinearMonicPolynomial A (fun i : Fin n ↦ (splittingProduct y).coeff i) =
      splittingProduct y := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have hm : (splittingProduct y).Monic := monic_prod_X_sub_C y Finset.univ
  have hd : (splittingProduct y).natDegree = n := by
    rw [splittingProduct, natDegree_prod_of_monic]
    · simp
    · exact fun i _ ↦ monic_X_sub_C (y i)
  conv_rhs => rw [hm.as_sum, hd]
  rw [curvilinearMonicPolynomial, curvilinearPolynomial]
  exact congrArg ((X ^ n) + ·)
    (Fin.sum_univ_eq_sum_range (fun i ↦ C ((splittingProduct y).coeff i) * X ^ i) n)

variable (B : Type*) [CommRing B] (n : ℕ)

/-- The universal monic polynomial, with its lower coefficients freely generated. -/
def genericMonicPolynomial : (MvPolynomial (Fin n) B)[X] :=
  curvilinearMonicPolynomial _ MvPolynomial.X

@[simp]
theorem genericMonicPolynomial_coeff (i : Fin n) :
    (genericMonicPolynomial B n).coeff i = MvPolynomial.X i :=
  curvilinearMonicPolynomial_coeff _ i

local notation "P" => MvPolynomial (Fin n) B
local notation "D" => SplittingAlgebra n (genericMonicPolynomial B n)

/-- The coefficient substitution determined by the ordered universal roots. -/
def genericSplittingCoefficientMap : P →ₐ[B] P :=
  MvPolynomial.aeval (fun i : Fin n ↦ (splittingProduct (MvPolynomial.X : Fin n → P)).coeff i)

@[simp]
theorem genericSplittingCoefficientMap_X (i : Fin n) :
    genericSplittingCoefficientMap B n (MvPolynomial.X i) =
      (splittingProduct (MvPolynomial.X : Fin n → P)).coeff i :=
  MvPolynomial.aeval_X _ i

theorem genericMonicPolynomial_map_coefficients :
    (genericMonicPolynomial B n).map (genericSplittingCoefficientMap B n).toRingHom =
      splittingProduct (MvPolynomial.X : Fin n → P) := by
  rw [genericMonicPolynomial, curvilinearMonic_map, ← curvilinearMonic_coeff_splittingProduct]
  congr 1
  funext i
  exact genericSplittingCoefficientMap_X B n i

/-- The polynomial ring on the roots as an algebra over the coefficient ring. -/
@[instance_reducible]
def genericSplittingCoefficientAlgebra : Algebra P P :=
  (genericSplittingCoefficientMap B n).toRingHom.toAlgebra

local notation "r" => splittingCoordinate (genericMonicPolynomial B n)

private def genericSplittingInverse : P →ₐ[B] D := MvPolynomial.aeval r

private theorem genericSplittingInverse_comp_coefficients :
    (genericSplittingInverse B n).comp (genericSplittingCoefficientMap B n) =
      IsScalarTower.toAlgHom B P D := by
  apply MvPolynomial.algHom_ext
  intro i
  change genericSplittingInverse B n (genericSplittingCoefficientMap B n (MvPolynomial.X i)) =
    algebraMap P D (MvPolynomial.X i)
  have hRoots : (genericSplittingInverse B n).toRingHom ∘ MvPolynomial.X = (r : Fin n → D) :=
    funext fun j ↦ MvPolynomial.aeval_X r j
  rw [genericSplittingCoefficientMap_X]
  change (genericSplittingInverse B n).toRingHom
      ((splittingProduct (MvPolynomial.X : Fin n → P)).coeff i) = _
  rw [← Polynomial.coeff_map, splittingProduct_map, hRoots,
    ← map_eq_splittingProduct_coordinate, Polynomial.coeff_map, genericMonicPolynomial_coeff]

private def genericSplittingForwardOverCoefficients :
    @AlgHom P D P _ _ _ inferInstance (genericSplittingCoefficientAlgebra B n) :=
  @splittingLift P P _ _ n (genericSplittingCoefficientAlgebra B n)
    (genericMonicPolynomial B n) MvPolynomial.X (genericMonicPolynomial_map_coefficients B n)

private def genericSplittingForwardRingHom : D →+* P :=
  @AlgHom.toRingHom P D P _ _ _ inferInstance (genericSplittingCoefficientAlgebra B n)
    (genericSplittingForwardOverCoefficients B n)

private theorem genericSplittingForwardRingHom_coefficient (c : P) :
    genericSplittingForwardRingHom B n (algebraMap P D c) = genericSplittingCoefficientMap B n c :=
  @AlgHom.commutes P D P _ _ _ inferInstance (genericSplittingCoefficientAlgebra B n)
    (genericSplittingForwardOverCoefficients B n) c

private def genericSplittingForward : D →ₐ[B] P where
  __ := genericSplittingForwardRingHom B n
  commutes' b := by
    change genericSplittingForwardRingHom B n (algebraMap B D b) = algebraMap B P b
    rw [IsScalarTower.algebraMap_apply B P D, genericSplittingForwardRingHom_coefficient]
    exact (genericSplittingCoefficientMap B n).commutes b

private theorem genericSplittingForward_coordinate (i : Fin n) :
    genericSplittingForward B n (r i) = MvPolynomial.X i :=
  @splittingLift_coordinate P P _ _ n (genericSplittingCoefficientAlgebra B n)
    (genericMonicPolynomial B n) MvPolynomial.X (genericMonicPolynomial_map_coefficients B n) i

private theorem genericSplittingForward_coefficient (c : P) :
    genericSplittingForward B n (algebraMap P D c) = genericSplittingCoefficientMap B n c :=
  genericSplittingForwardRingHom_coefficient B n c

/-- Over the original coefficient base, the generic ordered splitting algebra
is freely generated as a polynomial algebra by its ordered roots. -/
def genericSplittingEquiv : D ≃ₐ[B] P := by
  let f := genericSplittingForward B n
  let g := genericSplittingInverse B n
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    change f (g (MvPolynomial.X i)) = MvPolynomial.X i
    rw [show g (MvPolynomial.X i) = r i from MvPolynomial.aeval_X r i]
    exact genericSplittingForward_coordinate B n i
  · let h : D →ₐ[P] D :=
      { __ := (g.comp f).toRingHom
        commutes' := fun c ↦ by
          change g (f (algebraMap P D c)) = algebraMap P D c
          rw [genericSplittingForward_coefficient]
          exact DFunLike.congr_fun (genericSplittingInverse_comp_coefficients B n) c }
    have hId : h = AlgHom.id P D := by
      apply splittingAlgHom_ext
      intro i
      change g (f (r i)) = r i
      rw [genericSplittingForward_coordinate]
      exact MvPolynomial.aeval_X r i
    apply AlgHom.ext
    intro a
    change h a = a
    exact DFunLike.congr_fun hId a

@[simp]
theorem genericSplittingEquiv_coordinate (i : Fin n) :
    genericSplittingEquiv B n (r i) = MvPolynomial.X i :=
  genericSplittingForward_coordinate B n i

@[simp]
theorem genericSplittingEquiv_symm_X (i : Fin n) :
    (genericSplittingEquiv B n).symm (MvPolynomial.X i) = r i := by
  apply (genericSplittingEquiv B n).injective
  simp

@[simp]
theorem genericSplittingEquiv_coefficient (c : P) :
    genericSplittingEquiv B n (algebraMap P D c) = genericSplittingCoefficientMap B n c :=
  genericSplittingForward_coefficient B n c

/-- The scalar action of the coefficient ring on the polynomial ring of roots. -/
@[instance_reducible]
def genericSplittingRootModule : Module P P :=
  @Algebra.toModule P P _ _ (genericSplittingCoefficientAlgebra B n)

end QtSelection.Geometry.Column
