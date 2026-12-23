import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.HaimanLabelInvariants

/-!
# The scalar unit splits in every ordered input chart
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
variable (D : FerrersIndex.{u} n)
variable (R : Type u) [CommRing R] [Algebra (CoordinateRing K (ferrersWords D)) R]

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Red" => reducedOrderedChartRing K D
local notation "Fibre" => orderedChartFiberRing K D R

/-- The unit in an actual ordered chart admits a normalized scalar functional
after arbitrary affine base change. -/
theorem exists_orderedChartFiberLinearMap_one (hn : 0 < n) : ∃ p : Fibre →ₗ[R] R, p 1 = 1 := by
  obtain ⟨alt, hAlt⟩ := reducedOrderedChart_alternate_descends_charZero K D hn
  let B := orderedChartTautologicalBasis K D
  let q := ∏ i, orderedChartLabelledInclusion K D i (B i)
  let v := orderedChartTautologicalQuotientAlgHom K D hn q
  have hv : alt v = 1 := by
    calc
      _ = orderedChartAlternate K D q := DFunLike.congr_fun hAlt q
      _ = B.det B := orderedChartAlternate_product K D B
      _ = 1 := B.det_self
  let f : Red →ₗ[Chart] Chart := alt.comp (LinearMap.mul Chart Red v)
  have hf : f 1 = 1 := by
    change alt (v * 1) = 1
    rwa [mul_one]
  let e := TensorProduct.AlgebraTensorModule.rid Chart R R
  refine ⟨e.toLinearMap.comp (f.baseChange R), ?_⟩
  change e ((f.baseChange R) ((1 : R) ⊗ₜ[Chart] (1 : Red))) = 1
  rw [LinearMap.baseChange_tmul, hf, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]

section InputPair

variable {m : ℕ} (E : FerrersIndex.{u} m)
variable [Algebra (CoordinateRing K (ferrersWords E)) R]

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R

/-- The first ordered input embeds in their tensor product over any affine base. -/
theorem orderedChartFiber_includeLeft_injective (hm : 0 < m) :
    Function.Injective (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) := by
  obtain ⟨p, hp⟩ := exists_orderedChartFiberLinearMap_one K E R hm
  let q := (TensorProduct.rid R A).toLinearMap.comp (p.lTensor A)
  apply Function.LeftInverse.injective (g := q)
  intro x
  change TensorProduct.rid R A (p.lTensor A (x ⊗ₜ[R] (1 : B))) = x
  rw [LinearMap.lTensor_tmul, hp, TensorProduct.rid_tmul, one_smul]

/-- The second ordered input embeds in their tensor product over any affine base. -/
theorem orderedChartFiber_includeRight_injective (hn : 0 < n) :
    Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) := by
  obtain ⟨p, hp⟩ := exists_orderedChartFiberLinearMap_one K D R hn
  let q := (TensorProduct.lid R B).toLinearMap.comp (p.rTensor B)
  apply Function.LeftInverse.injective (g := q)
  intro x
  change TensorProduct.lid R B (p.rTensor B ((1 : A) ⊗ₜ[R] x)) = x
  rw [LinearMap.rTensor_tmul, hp, TensorProduct.lid_tmul, one_smul]

end InputPair

end QtSelection.Geometry.MonomialChart.Atlas
