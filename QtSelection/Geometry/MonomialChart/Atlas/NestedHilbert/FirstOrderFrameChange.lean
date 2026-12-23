import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicGauge

/-!
# First-order transport through a varying commuting-matrix frame
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix TrivSqZeroExt

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (Option ι) (Option ι) R
local notation "DualMat" => Matrix (Option ι) (Option ι) (DualNumber R)
local notation "DualVec" => (Option ι → DualNumber R)
local notation "splitM" => Matrix.dualNumberEquiv (R := R) (n := Option ι)

private theorem matrix_frame_firstOrder (U : Matˣ) (B X Y DX DY : Mat)
    (h₀ : (U : Mat) * X = Y * (U : Mat))
    (h₁ : (U : Mat) * DX + B * X = DY * (U : Mat) + Y * B) :
    DY = (U : Mat) * DX * (↑(U⁻¹) : Mat) +
      ((B * (↑(U⁻¹) : Mat)) * Y - Y * (B * (↑(U⁻¹) : Mat))) := by
  have hx : X * (↑(U⁻¹) : Mat) = (↑(U⁻¹) : Mat) * Y := by
    calc
      X * (↑(U⁻¹) : Mat) = ((↑(U⁻¹) : Mat) * ((U : Mat) * X)) * (↑(U⁻¹) : Mat) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑(U⁻¹) : Mat) * Y := by
        rw [h₀, mul_assoc ((↑(U⁻¹) : Mat)), mul_assoc Y, Units.mul_inv, mul_one]
  have h := congrArg (fun M : Mat ↦ M * (↑(U⁻¹) : Mat)) h₁
  change ((U : Mat) * DX + B * X) * (↑(U⁻¹) : Mat) =
    (DY * (U : Mat) + Y * B) * (↑(U⁻¹) : Mat) at h
  rw [add_mul, add_mul, mul_assoc B, hx, ← mul_assoc B, mul_assoc DY, Units.mul_inv, mul_one,
    mul_assoc Y] at h
  exact eq_sub_of_add_eq h.symm |>.trans (by abel)

/-- On dual-number matrices, varying the frame adds precisely the
commutator with its first-order logarithmic derivative. -/
theorem matrix_frame_dual_snd (U : Matˣ) (A X Y : DualMat)
    (hA : (splitM A).fst = (U : Mat)) (h : A * X = Y * A) :
    (splitM Y).snd =
      (U : Mat) * (splitM X).snd * (↑(U⁻¹) : Mat) +
        (((splitM A).snd * (↑(U⁻¹) : Mat)) * (splitM Y).fst -
          (splitM Y).fst * ((splitM A).snd * (↑(U⁻¹) : Mat))) := by
  have hsplit := congrArg splitM h
  rw [map_mul, map_mul] at hsplit
  have h₀ := congrArg TrivSqZeroExt.fst hsplit
  have h₁ := congrArg TrivSqZeroExt.snd hsplit
  change (splitM A).fst * (splitM X).fst = (splitM Y).fst * (splitM A).fst at h₀
  change (splitM A).fst * (splitM X).snd + (splitM A).snd * (splitM X).fst =
    (splitM Y).fst * (splitM A).snd + (splitM Y).snd * (splitM A).fst at h₁
  rw [hA] at h₀ h₁
  exact matrix_frame_firstOrder U (splitM A).snd (splitM X).fst (splitM Y).fst
    (splitM X).snd (splitM Y).snd h₀ (h₁.trans (add_comm _ _))

private theorem matrix_mulVec_dual_fst (A : DualMat) (x : DualVec) :
    (fun i ↦ (A *ᵥ x) i |>.fst) = (splitM A).fst *ᵥ (fun i ↦ (x i).fst) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul]
  rfl

private theorem matrix_mulVec_dual_snd (A : DualMat) (x : DualVec) :
    (fun i ↦ (A *ᵥ x) i |>.snd) =
      (splitM A).fst *ᵥ (fun i ↦ (x i).snd) + (splitM A).snd *ᵥ (fun i ↦ (x i).fst) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
    Finset.sum_add_distrib, Pi.add_apply]
  rfl

/-- The same varying frame adds the logarithmic derivative acting on the
target cyclic vector. -/
theorem matrix_frame_dual_vectorSnd (U : Matˣ) (A : DualMat) (x y : DualVec)
    (hA : (splitM A).fst = (U : Mat)) (h : A *ᵥ x = y) :
    (fun i ↦ (y i).snd) =
      (U : Mat) *ᵥ (fun i ↦ (x i).snd) +
        ((splitM A).snd * (↑(U⁻¹) : Mat)) *ᵥ (fun i ↦ (y i).fst) := by
  have h₀ := matrix_mulVec_dual_fst A x
  have h₁ := matrix_mulVec_dual_snd A x
  rw [h, hA] at h₀ h₁
  rw [h₁, h₀, Matrix.mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one]

end QtSelection.Geometry.NestedCommutator
