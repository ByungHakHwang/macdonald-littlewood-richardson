import QtSelection.Geometry.Polygraph.BlockAlternating
import QtSelection.Geometry.Polygraph.CoordinateAxes

/-!
# Projection onto the alternating part of the polygraph
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] [CharZero K] (ι β : Type*) [Fintype ι] [Fintype β] [DecidableEq ι]

local notation "A" => CoordinateRing K ι (β × ι)
local notation "V" => VerticalRing K ι
local notation "G" => (β → Equiv.Perm ι)

omit [Fintype ι] [Fintype β] [DecidableEq ι] in
theorem blockLabelMap_mul (v w : G) :
    blockLabelMap ι β (v * w) = blockLabelMap ι β v ∘ blockLabelMap ι β w := by
  funext ⟨b, i⟩
  rfl

theorem blockLabelSign_mul (v w : G) :
    blockLabelSign ι β (v * w) = blockLabelSign ι β v * blockLabelSign ι β w := by
  simp [blockLabelSign, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

theorem blockLabelSign_inv (w : G) : blockLabelSign ι β w⁻¹ = blockLabelSign ι β w := by
  simp [blockLabelSign, Pi.inv_apply, map_inv, Int.units_inv_eq_self]

theorem blockLabelSign_one : blockLabelSign ι β (1 : G) = 1 := by
  simp [blockLabelSign]

theorem blockLabelSign_square (w : G) : blockLabelSign ι β w * blockLabelSign ι β w = 1 := by
  calc
    _ = blockLabelSign ι β w⁻¹ * blockLabelSign ι β w :=
      congrArg (fun x ↦ x * blockLabelSign ι β w) (blockLabelSign_inv ι β w).symm
    _ = _ := by rw [← blockLabelSign_mul, inv_mul_cancel, blockLabelSign_one]

/-- The action on added labels is linear over the original vertical variables. -/
def relabelAddedVerticalLinear (g : β × ι → β × ι) : A →ₗ[V] A where
  __ := (relabelAdded K ι (β × ι) g).toAddMonoidHom
  map_smul' c a := by
    change relabelAdded K ι (β × ι) g (c • a) = c • relabelAdded K ι (β × ι) g a
    simp only [Algebra.smul_def, map_mul]
    change relabelAdded K ι (β × ι) g (originalCoordinates K ι (β × ι)
        (rename (fun i : ι ↦ (i, true)) c)) * _ = _
    rw [relabelAdded_originalCoordinates]
    rfl

variable [DecidableEq β]

/-- Unnormalized sum of relabellings with their product of signs. -/
def blockAlternation (a : A) : A :=
  ∑ w : G, blockLabelSign ι β w • relabelAdded K ι (β × ι) (blockLabelMap ι β w) a

omit [CharZero K] in
theorem blockAlternation_isBlockAlternating (a : A) :
    IsBlockAlternating K ι β (blockAlternation K ι β a) := by
  classical
  intro v
  unfold blockAlternation
  rw [map_sum, Finset.smul_sum]
  calc
    _ = ∑ w : G, blockLabelSign ι β w •
          relabelAdded K ι (β × ι) (blockLabelMap ι β (v * w)) a := by
      apply Finset.sum_congr rfl
      intro w _
      rw [map_zsmul, blockLabelMap_mul, ← relabelAdded_comp]
      rfl
    _ = ∑ w : G, blockLabelSign ι β (v⁻¹ * w) •
          relabelAdded K ι (β × ι) (blockLabelMap ι β w) a := by
      apply Fintype.sum_equiv (Equiv.mulLeft v)
      intro w
      simp
    _ = _ := by
      simp only [blockLabelSign_mul, blockLabelSign_inv, mul_smul]

omit [CharZero K] in
/-- The unnormalized sum acts by the size of the relabelling group on
block-alternating functions. -/
theorem blockAlternation_of_isBlockAlternating {a : A} (ha : IsBlockAlternating K ι β a) :
    blockAlternation K ι β a = (Fintype.card G) • a := by
  unfold blockAlternation
  have he (w : G) :
      blockLabelSign ι β w • relabelAdded K ι (β × ι) (blockLabelMap ι β w) a = a := by
    rw [ha w, ← mul_smul, blockLabelSign_square, one_smul]
  simp only [he, Finset.sum_const, Finset.card_univ]

/-- Normalized projection to the product-sign part, over the vertical coefficients. -/
def blockAlternatingProjector : A →ₗ[V] A :=
  (C (((Fintype.card G : ℕ) : K)⁻¹) : V) •
    ∑ w : G, (blockLabelSign ι β w : V) •
      relabelAddedVerticalLinear K ι β (blockLabelMap ι β w)

omit [CharZero K] in
theorem blockAlternatingProjector_apply (a : A) :
    blockAlternatingProjector K ι β a =
      (C (((Fintype.card G : ℕ) : K)⁻¹) : V) • blockAlternation K ι β a := by
  simp only [blockAlternatingProjector, blockAlternation, LinearMap.smul_apply,
    LinearMap.sum_apply, Int.cast_smul_eq_zsmul]
  rfl

theorem blockAlternatingProjector_fixed {a : A} (ha : IsBlockAlternating K ι β a) :
    blockAlternatingProjector K ι β a = a := by
  rw [blockAlternatingProjector_apply, blockAlternation_of_isBlockAlternating K ι β ha,
    ← Nat.cast_smul_eq_nsmul V, ← mul_smul]
  have hc : ((Fintype.card G : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← map_natCast C, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]

omit [CharZero K] in
theorem blockAlternatingProjector_image (a : A) :
    IsBlockAlternating K ι β (blockAlternatingProjector K ι β a) := by
  intro v
  rw [blockAlternatingProjector_apply]
  change relabelAddedVerticalLinear K ι β (blockLabelMap ι β v)
    ((C (((Fintype.card G : ℕ) : K)⁻¹) : V) • blockAlternation K ι β a) = _
  rw [map_smul]
  have hw := blockAlternation_isBlockAlternating K ι β a v
  change relabelAddedVerticalLinear K ι β (blockLabelMap ι β v) (blockAlternation K ι β a) =
    _ at hw
  rw [hw, smul_comm]

end QtSelection.Geometry.Polygraph
