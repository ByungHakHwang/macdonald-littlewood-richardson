import QtSelection.Geometry.Character.HaimanAxisKoszulComplex
import QtSelection.Geometry.Character.KoszulAugmentation
import QtSelection.Geometry.Column.TanisakiQuotient

/-!
# Degree zero of the horizontal Koszul complex

The augmentation identifies degree-zero homology with the actual
scheme-theoretic horizontal-zero quotient.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev orderedLabels (n : ℕ) : Type := OrderedLabel.{0} n

local notation "L" => orderedLabels μ.card
local notation "F" => monomialIsospectralFiberRing K μ
local notation "C'" => monomialAxisKoszulComplex K μ false
local notation "coordinates" => (fun i : L ↦ monomialIsospectralFiberCoordinate K μ (i, false))

private abbrev baseChange (r : ℕ) :
    monomialAxisKoszulTerm K μ r ≃ₗ[K] Koszul.grade F L r :=
  (Koszul.gradeBaseChangeEquiv (R := K) (ι := L) F r).restrictScalars K

/-- Augment the horizontal coordinate complex to its horizontal-zero quotient. -/
def monomialHorizontalKoszulAugmentation :
    monomialAxisKoszulTerm K μ 0 →ₗ[K] Column.monomialFiberHorizontalZero K μ :=
  ((Koszul.augmentation coordinates).restrictScalars K).comp (baseChange K μ 0).toLinearMap

theorem monomialHorizontalKoszulAugmentation_surjective :
    Function.Surjective (monomialHorizontalKoszulAugmentation K μ) :=
  (Koszul.augmentation_surjective coordinates).comp (baseChange K μ 0).surjective

private theorem monomialHorizontalKoszul_range_eq_ker :
    (C').boundaries 0 = LinearMap.ker (monomialHorizontalKoszulAugmentation K μ) := by
  ext x
  let e₀ := baseChange K μ 0
  let e₁ := baseChange K μ 1
  change (∃ z, e₀.symm (Koszul.gradeBoundary coordinates 0 (e₁ z)) = x) ↔
    Koszul.augmentation coordinates (e₀ x) = 0
  rw [← LinearMap.mem_ker, ← Koszul.range_gradeBoundary_eq_ker_augmentation]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨e₁ z, (e₀.eq_symm_apply.mp hz.symm).symm⟩,
    fun ⟨z, hz⟩ ↦ ⟨e₁.symm z, by rw [LinearEquiv.apply_symm_apply, hz, LinearEquiv.symm_apply_apply]⟩⟩

/-- The zero-th homology of the actual horizontal Koszul complex is the
fibre quotient by the horizontal coordinates. -/
def monomialHorizontalKoszulHomologyZeroEquiv :
    (C').homology 0 ≃ₗ[K] Column.monomialFiberHorizontalZero K μ := by
  let P : Submodule K (monomialAxisKoszulTerm K μ 0) := (C').cycles 0
  let _ : AddCommGroup P := Submodule.addCommGroup (R := K) (M := monomialAxisKoszulTerm K μ 0) P
  let _ : Module K P := Submodule.module (R := K) (M := monomialAxisKoszulTerm K μ 0) P
  let f : P →ₗ[K] Column.monomialFiberHorizontalZero K μ :=
    (monomialHorizontalKoszulAugmentation K μ).comp P.subtype
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := monomialHorizontalKoszulAugmentation_surjective K μ y
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩
  have hker : (C').boundariesInCycles 0 = LinearMap.ker f := by
    rw [LinearChain.boundariesInCycles, monomialHorizontalKoszul_range_eq_ker K μ,
      LinearMap.ker_comp]
  exact (Submodule.quotEquivOfEq (R := K) (M := P) _ _ hker).trans (f.quotKerEquivOfSurjective hf)

end QtSelection.Geometry.Character
