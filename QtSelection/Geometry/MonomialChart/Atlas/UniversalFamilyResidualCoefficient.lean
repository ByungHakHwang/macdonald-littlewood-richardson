import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineRestriction
import QtSelection.Geometry.AffineFamily.ResidualKernelCongruence

/-!
# Extension of scalars for the residual quotient in affine chart coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane)

universe u

variable (S : Type u) [CommRing S] {X : Scheme.{u}} {n m : ℕ}
  (f : X ⟶ hilbertScheme S n) (g : X ⟶ hilbertScheme S m)
  {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  (j : Spec (CommRingCat.of R) ⟶ X) (k : Spec (CommRingCat.of T) ⟶ X)
  (h : k = Spec.algebraMap R T ≫ j)

local notation "F" => familyOfAffineHilbertPoint S n (j ≫ f)
local notation "G" => familyOfAffineHilbertPoint S m (j ≫ g)
local notation "F'" => familyOfAffineHilbertPoint S n (k ≫ f)
local notation "G'" => familyOfAffineHilbertPoint S m (k ≫ g)

include h in
private theorem affineClassifyingFamily_coefficient {l : ℕ} (p : X ⟶ hilbertScheme S l) :
    (familyOfAffineHilbertPoint S l (j ≫ p)).baseChange (algebraMap R T) =
      familyOfAffineHilbertPoint S l (k ≫ p) :=
  (familyOfAffineHilbertPoint_baseChange S l (j ≫ p) (algebraMap R T)).symm.trans
    (congrArg (familyOfAffineHilbertPoint S l)
      ((Category.assoc (Spec.algebraMap R T) j p).symm.trans
        (congrArg (fun y ↦ y ≫ p) h.symm)))

/-- The coefficient map on the residual kernel for two independently
classified affine families. -/
def hilbertUniversalResidualCoefficient
    (hI : (G).ideal ≤ (F).ideal) (hI' : (G').ideal ≤ (F').ideal) :
    (AffineFamily.containmentKernel (F) (G) hI : Type u) →ₗ[R]
      (AffineFamily.containmentKernel (F') (G') hI' : Type u) :=
  AffineFamily.containmentKernelCoefficientMapOfEq hI hI'
    (affineClassifyingFamily_coefficient S j k h f)
    (affineClassifyingFamily_coefficient S j k h g)

theorem hilbertUniversalResidualCoefficient_isBaseChange
    (hI : (G).ideal ≤ (F).ideal) (hI' : (G').ideal ≤ (F').ideal) :
    IsBaseChange T (hilbertUniversalResidualCoefficient S f g j k h hI hI') :=
  AffineFamily.containmentKernelCoefficientMapOfEq_isBaseChange _ _ _ _

theorem hilbertUniversalResidualCoefficient_isLocalizedModule
    (hI : (G).ideal ≤ (F).ideal) (hI' : (G').ideal ≤ (F').ideal)
    (M : Submonoid R) [IsLocalization M T] :
    IsLocalizedModule M (hilbertUniversalResidualCoefficient S f g j k h hI hI') :=
  (isLocalizedModule_iff_isBaseChange M T _).mpr
    (hilbertUniversalResidualCoefficient_isBaseChange S f g j k h hI hI')

end QtSelection.Geometry.MonomialChart.Atlas
