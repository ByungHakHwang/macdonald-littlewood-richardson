import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyResidual
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualPoint
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AffinePair

/-!
# The residual kernel sheaf of the nested Hilbert scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane)

universe u

variable (S : Type u) [CommRing S] (n : ℕ)

local notation "Nested" => nestedHilbertScheme S n (n + 1)
local notation "toBase" => nestedHilbertToBase S n (n + 1)
local notation "iN" => nestedHilbertInclusion S n (n + 1)
local notation "PlaneScheme" => hilbertPlaneOver S (toBase)
local notation "fstN" => iN ≫ pullback.fst (hilbertToBase S n) (hilbertToBase S (n + 1))
local notation "sndN" => iN ≫ pullback.snd (hilbertToBase S n) (hilbertToBase S (n + 1))

/-- The embedded first family over the actual nested Hilbert scheme. -/
abbrev nestedFirstUniversalIdeal : Scheme.IdealSheafData PlaneScheme :=
  hilbertUniversalFamilyIdeal S (toBase) (fstN)

/-- The embedded second family over the actual nested Hilbert scheme. -/
abbrev nestedSecondUniversalIdeal : Scheme.IdealSheafData PlaneScheme :=
  hilbertUniversalFamilyIdeal S (toBase) (sndN)

theorem nestedSecondUniversalIdeal_le_first :
    nestedSecondUniversalIdeal S n ≤ nestedFirstUniversalIdeal S n := by
  intro U
  let a := U.2.fromSpec ≫ pullback.fst (toBase) (Spec.algebraMap S (Plane (R := S)))
  let ε := hilbertPlaneEvaluation S (toBase) U.2.fromSpec
  change (familyOfAffineHilbertPoint S (n + 1) (U.2.fromSpec ≫
      pullback.fst (toBase) (Spec.algebraMap S (Plane (R := S))) ≫ (sndN))).ideal.map ε ≤
    (familyOfAffineHilbertPoint S n (U.2.fromSpec ≫
      pullback.fst (toBase) (Spec.algebraMap S (Plane (R := S))) ≫ (fstN))).ideal.map ε
  apply Ideal.map_mono
  simpa only [nestedHilbertFirstFamily, nestedHilbertSecondFamily, Category.assoc, a] using
    (nestedHilbert_affinePoint_containment S n a)

local notation "Z₀" => hilbertUniversalFamilyScheme S (toBase) (fstN)
local notation "Z₁" => hilbertUniversalFamilyScheme S (toBase) (sndN)

/-- The first embedded family is a closed subscheme of the second. -/
def nestedUniversalFamilyInclusion : Z₀ ⟶ Z₁ :=
  Scheme.IdealSheafData.inclusion (nestedSecondUniversalIdeal_le_first S n)

local notation "π₀" => hilbertUniversalFamilyToBase S (toBase) (fstN)
local notation "π₁" => hilbertUniversalFamilyToBase S (toBase) (sndN)

@[reassoc (attr := simp)]
theorem nestedUniversalFamilyInclusion_over_base :
    nestedUniversalFamilyInclusion S n ≫ π₁ = π₀ := by
  exact Scheme.IdealSheafData.inclusion_subschemeι_assoc (nestedSecondUniversalIdeal_le_first S n) _

/-- The residual module is the kernel of the tautological restriction. -/
def nestedResidualSheaf : Scheme.Modules Nested :=
  hilbertUniversalResidualModule S (toBase) (fstN) (sndN) (nestedSecondUniversalIdeal_le_first S n)

end QtSelection.Geometry.MonomialChart.Atlas
