import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualSheaf
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyResidualTilde

/-!
# Affine sections of the actual nested residual sheaf
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] (n : ℕ)
  {R : Type u} [CommRing R] [Algebra S R]

local notation "Nested" => nestedHilbertScheme S n (n + 1)
local notation "toBase" => nestedHilbertToBase S n (n + 1)
local notation "iN" => nestedHilbertInclusion S n (n + 1)
local notation "fstN" => iN ≫ pullback.fst (hilbertToBase S n) (hilbertToBase S (n + 1))
local notation "sndN" => iN ≫ pullback.snd (hilbertToBase S n) (hilbertToBase S (n + 1))

/-- On an affine open of the nested Hilbert scheme, sections of the actual
residual sheaf form the kernel between the classified coordinate algebras. -/
def nestedResidualAffineSectionIso (j : Spec (CommRingCat.of R) ⟶ Nested) [IsOpenImmersion j]
    (h : j ≫ toBase = Spec.algebraMap S R) :=
  hilbertUniversalResidualModuleAffineIso S (toBase) (fstN) (sndN)
    (nestedSecondUniversalIdeal_le_first S n) j h
    (hilbertUniversalFamilyAffineContainment_le S (toBase) (fstN) (sndN)
      (nestedSecondUniversalIdeal_le_first S n) j h)

/-- Restricting the actual residual sheaf to any affine chart gives the
sheaf associated to the classified incidence kernel over the chart ring. -/
def nestedResidualAffineTildeIso (j : Spec (CommRingCat.of R) ⟶ Nested) [IsOpenImmersion j]
    (h : j ≫ toBase = Spec.algebraMap S R) :=
  hilbertUniversalResidualAffineTildeIso S (toBase) (fstN) (sndN)
    (nestedSecondUniversalIdeal_le_first S n) j h

end QtSelection.Geometry.MonomialChart.Atlas
