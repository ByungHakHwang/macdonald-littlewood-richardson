import QtSelection.Geometry.AffineFamily.ResidualKernelTensor

/-!
# Comparison of incidence kernels after reclassifying the two families
-/

noncomputable section

namespace QtSelection.Geometry.AffineFamily

variable {σ R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {n m : ℕ}
  {F : AffineFamily σ R n} {G : AffineFamily σ R m}
  {F' : AffineFamily σ T n} {G' : AffineFamily σ T m}
  (hG : G.ideal ≤ F.ideal) (hG' : G'.ideal ≤ F'.ideal)
  (hF : F.baseChange (algebraMap R T) = F') (h : G.baseChange (algebraMap R T) = G')

local notation "L" => containmentKernel F G hG
local notation "L'" => containmentKernel F' G' hG'

/-- The coefficient map between the two residual kernels given in independently
classified fibre coordinates. -/
def containmentKernelCoefficientMapOfEq : L →ₗ[R] L' := by
  subst F'
  subst G'
  exact containmentKernelCoefficientMap (T := T) F G hG

/-- In the new coordinates the coefficient map acts coefficientwise on a
polynomial representative of the larger quotient. -/
theorem containmentKernelCoefficientMapOfEq_val_mk (x : L) (p : MvPolynomial σ R)
    (hp : x.val = Ideal.Quotient.mk G.ideal p) :
    (containmentKernelCoefficientMapOfEq hG hG' hF h x).val =
      Ideal.Quotient.mk G'.ideal (MvPolynomial.map (algebraMap R T) p) := by
  subst F'
  subst G'
  exact containmentKernelCoefficientMap_val_of_mk F G hG x p hp

/-- The coefficient map continues to give extension of scalars after the
two target families have been reclassified in their independent coordinates. -/
theorem containmentKernelCoefficientMapOfEq_isBaseChange :
    IsBaseChange T (containmentKernelCoefficientMapOfEq hG hG' hF h) := by
  subst F'
  subst G'
  exact containmentKernelCoefficientMap_isBaseChange T F G hG

end QtSelection.Geometry.AffineFamily
