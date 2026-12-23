import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedResidualLabels
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualCycle
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FieldBlocks

/-!
# Compatible cycles for the two ordered nested presentations

For a fixed geometric nested pair, a preceding ordered tuple has the
smaller cycle exactly when appending the residual label gives the larger
cycle. The criterion follows by cancellation of the residual monic factor.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open MvPolynomial CycleForm

universe u

variable (S : Type u) [CommRing S] (n m : ℕ)

/-- Forget the larger family in the nested incidence. -/
abbrev nestedHilbertFirstProjection : nestedHilbertScheme S n m ⟶ hilbertScheme S n :=
  nestedHilbertInclusion S n m ≫ pullback.fst (hilbertToBase S n) (hilbertToBase S m)

@[reassoc]
theorem nestedHilbertFirstProjection_comp_base :
    nestedHilbertFirstProjection S n m ≫ hilbertToBase S n =
      nestedHilbertSecondProjection S n m ≫ hilbertToBase S m := by
  simp only [nestedHilbertFirstProjection, nestedHilbertSecondProjection, Category.assoc, pullback.condition]

variable [Algebra ℚ S]

/-- Compatibility of field-valued cycles can be checked in the polynomial
form of the embedded family. -/
theorem familyToFerrers_comp_cycle_iff {K : Type u} [Field K] [Algebra S K]
    {r : ℕ} (hr : 0 < r) (F : AffineFamily PlaneVar K r) (p : OrderedLabel.{u} r → K × K) :
    familyToFerrers (S := S) hr F ≫ ferrersCycleMap S hr = orderedPointOf S p ≫ orderedCycleMap S r ↔
      planeFamilyForm F = orderedPointForm p :=
  ((hasIsospectralLift_iff_hasOrderedCoefficientLift S hr _ p).trans
    (hasOrderedCoefficientLift_iff S hr _ p)).symm.trans (hasIsospectralLift_family_iff S hr F p)

variable {K : Type u} [Field K] [Algebra S K] (k : ℕ)

local notation "N" => nestedHilbertScheme S (k + 1) ((k + 1) + 1)
local notation "p₁" => nestedHilbertFirstProjection S (k + 1) ((k + 1) + 1)
local notation "p₂" => nestedHilbertSecondProjection S (k + 1) ((k + 1) + 1)
local notation "h₁" => Nat.succ_pos k
local notation "h₂" => Nat.succ_pos (k + 1)

/-- The residual plane coordinate pair at an affine field-valued nested point. -/
def nestedHilbertFieldResidualPair (z : Spec (CommRingCat.of K) ⟶ N) : K × K :=
  let F := nestedHilbertSecondFamily S (k + 1) ((k + 1) + 1)
    (z ≫ nestedHilbertInclusion S (k + 1) ((k + 1) + 1))
  let h := nestedHilbert_affinePoint_containment S (k + 1) z
  (AffineFamily.residualPoint F h (X .x), AffineFamily.residualPoint F h (X .y))

omit [Algebra ℚ S] in
/-- The residual plane morphism followed by the singleton-coordinate
identification is the singleton with the computed residual pair. -/
theorem nestedHilbertFieldResidualOrderedPoint (z : Spec (CommRingCat.of K) ⟶ N)
    (hz : z ≫ p₁ ≫ hilbertToBase S (k + 1) = Spec.algebraMap S K) :
    z ≫ nestedHilbertResidualToPlane S (k + 1) ≫ (orderedSingletonPlaneIso S).inv =
      orderedPointOf S (fun _ : OrderedLabel.{u} 1 ↦ nestedHilbertFieldResidualPair S k z) := by
  rw [← Category.assoc, comp_nestedHilbertResidualToPlane S (k + 1) z hz,
    specMap_aeval_comp_orderedSingletonPlaneIso_inv]
  rfl

/-- Appending the residual label converts precisely the compatible ordering of
its smaller nested family into a compatible ordering of the larger family. -/
theorem nestedHilbertFieldResidualCycle_iff (z : Spec (CommRingCat.of K) ⟶ N)
    (hz : z ≫ p₁ ≫ hilbertToBase S (k + 1) = Spec.algebraMap S K)
    (p : OrderedLabel.{u} (k + 1) → K × K) :
    ((z ≫ p₂) ≫ ferrersCycleMap S h₂ =
      orderedPointOf S (orderedAppend p (fun _ : OrderedLabel.{u} 1 ↦ nestedHilbertFieldResidualPair S k z)) ≫
        orderedCycleMap S ((k + 1) + 1)) ↔
    ((z ≫ p₁) ≫ ferrersCycleMap S h₁ = orderedPointOf S p ≫ orderedCycleMap S (k + 1)) := by
  let F := nestedHilbertFirstFamily S (k + 1) ((k + 1) + 1) (z ≫ nestedHilbertInclusion S (k + 1) ((k + 1) + 1))
  let G := nestedHilbertSecondFamily S (k + 1) ((k + 1) + 1) (z ≫ nestedHilbertInclusion S (k + 1) ((k + 1) + 1))
  let d := nestedHilbertFieldResidualPair S k z
  have hz' : (z ≫ p₂) ≫ hilbertToBase S ((k + 1) + 1) = Spec.algebraMap S K := by
    rw [Category.assoc, ← nestedHilbertFirstProjection_comp_base]
    exact hz
  have hzF : (z ≫ p₁) ≫ hilbertToBase S (k + 1) = Spec.algebraMap S K := (Category.assoc ..).trans hz
  have hF : familyToFerrers (S := S) h₁ F = z ≫ p₁ := by
    have hFam : F = familyOfAffineHilbertPoint S (k + 1) (z ≫ p₁) := by
      simp only [F, nestedHilbertFirstFamily, nestedHilbertFirstProjection, Category.assoc]
    rw [hFam]
    exact familyOfAffineHilbertPoint_classifies S (k + 1) (z ≫ p₁) hzF
  have hG : familyToFerrers (S := S) h₂ G = z ≫ p₂ := by
    have hFam : G = familyOfAffineHilbertPoint S ((k + 1) + 1) (z ≫ p₂) := by
      simp only [G, nestedHilbertSecondFamily, nestedHilbertSecondProjection, Category.assoc]
    rw [hFam]
    exact familyOfAffineHilbertPoint_classifies S ((k + 1) + 1) (z ≫ p₂) hz'
  rw [← hG, ← hF, familyToFerrers_comp_cycle_iff, familyToFerrers_comp_cycle_iff]
  have hFact : planeFamilyForm G = (Polynomial.X - Polynomial.C (linearForm d)) * planeFamilyForm F :=
    planeFamilyForm_nested F G (nestedHilbert_affinePoint_containment S (k + 1) z)
  have hApp : orderedPointForm (orderedAppend p (fun _ : OrderedLabel.{u} 1 ↦ d)) =
      (Polynomial.X - Polynomial.C (linearForm d)) * orderedPointForm p := by
    have hd : orderedPointForm (fun _ : OrderedLabel.{u} 1 ↦ d) =
        Polynomial.X - Polynomial.C (linearForm d) := by
      rw [orderedPointForm_eq_diagonal, form_diagonal]
      simp [linearForm]
    rw [orderedPointForm, orderedCycle_orderedAppend, cyclePolynomial_add]
    change orderedPointForm p * orderedPointForm (fun _ : OrderedLabel.{u} 1 ↦ d) = _
    rw [hd, mul_comm]
  change planeFamilyForm G = orderedPointForm (orderedAppend p (fun _ : OrderedLabel.{u} 1 ↦ d)) ↔ _
  rw [hFact, hApp]
  exact ⟨mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero _), congrArg _⟩

end QtSelection.Geometry.MonomialChart.Atlas
