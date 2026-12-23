import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedOverlapComplex
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FirstOrderFrameChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedFrameMatrix

/-!
# Changes of frame on actual dual-number lifts of an adjacent pair
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart MonomialChart.Representable TrivSqZeroExt

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {e d : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e) (Q : AdaptedNestedPoint R d)

local notation "Big[" T "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint T))
local notation "Small[" T "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint T))
local notation "Mat" => Matrix (Option ι) (Option ι) R
local notation "DualMat" => Matrix (Option ι) (Option ι) (DualNumber R)
local notation "splitM" => Matrix.dualNumberEquiv (R := R) (n := Option ι)
local notation "Par" => linePreserving (R := R) (ι := ι)

variable (h : Big[P] = Big[Q]) (k : Small[P] = Small[Q])

private theorem adaptedFrameConjugation_val_eq_of_matrix (U : Matˣ)
    (hU : ∀ z, (U : Mat) *ᵥ z = adaptedFrameTransition P Q h z) (C : Par) :
    (adaptedFrameConjugation P Q h k C).val = (U : Mat) * C.val * (↑(U⁻¹) : Mat) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have hC := adaptedFrameConjugation_mulVec P Q h k C
    ((↑(U⁻¹) : Mat) *ᵥ Pi.single j 1)
  simp only [← hU, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at hC
  simpa only [mul_assoc] using hC

set_option maxHeartbeats 2200000 in
/-- When a change of frame of lifted families is reduced to the two special
frames, the resulting derivations agree after quotienting by changes of frame. -/
theorem adaptedGaugeSliceTransition_of_dualMatrix
    (p : AdaptedDualLifts P) (q : AdaptedDualLifts Q)
    (U : Matˣ) (A : DualMat)
    (hU : ∀ z, (U : Mat) *ᵥ z = adaptedFrameTransition P Q h z)
    (hA : (splitM A).fst = (U : Mat))
    (hx : A * p.val.x.val = q.val.x.val * A)
    (hy : A * p.val.y.val = q.val.y.val * A)
    (hv : A *ᵥ p.val.vector = q.val.vector)
    (hD : (splitM A).snd * (↑(U⁻¹) : Mat) ∈ Par) :
    adaptedGaugeSliceTransition P Q h k (adaptedDualLiftEquivSlice P p) =
      adaptedDualLiftEquivSlice Q q := by
  let F := adaptedFramedDirectionTransition P Q h k
  let Z := adaptedDualLiftEquivSlice P p
  let Z' := adaptedDualLiftEquivSlice Q q
  let D : Par := ⟨(splitM A).snd * (↑(U⁻¹) : Mat), hD⟩
  let g := lineFramedGaugeLinear Q.x Q.y Q.commute Q.vector
  have hxP : (splitM p.val.x.val).snd = Z.val.1.val.1.val := by
    ext i j
    exact (adaptedDualLiftEquivSlice_x P p i j).symm
  have hxQ : (splitM q.val.x.val).snd = Z'.val.1.val.1.val := by
    ext i j
    exact (adaptedDualLiftEquivSlice_x Q q i j).symm
  have hyP : (splitM p.val.y.val).snd = Z.val.1.val.2.val := by
    ext i j
    exact (adaptedDualLiftEquivSlice_y P p i j).symm
  have hyQ : (splitM q.val.y.val).snd = Z'.val.1.val.2.val := by
    ext i j
    exact (adaptedDualLiftEquivSlice_y Q q i j).symm
  have hx₀ : (splitM q.val.x.val).fst = Q.x.val :=
    congrArg (fun t : AdaptedNestedPoint R d ↦ t.x.val) q.property
  have hy₀ : (splitM q.val.y.val).fst = Q.y.val :=
    congrArg (fun t : AdaptedNestedPoint R d ↦ t.y.val) q.property
  have hv₀ : (fun i ↦ (q.val.vector i).fst) = Q.vector :=
    congrArg (fun t : AdaptedNestedPoint R d ↦ t.vector) q.property
  have hX := matrix_frame_dual_snd U A p.val.x.val q.val.x.val hA hx
  have hY := matrix_frame_dual_snd U A p.val.y.val q.val.y.val hA hy
  have hV := matrix_frame_dual_vectorSnd U A p.val.vector q.val.vector hA hv
  rw [hxP, hxQ, hx₀] at hX
  rw [hyP, hyQ, hy₀] at hY
  rw [hv₀] at hV
  have hsum : Z'.val = F Z.val + g D := by
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        change Z'.val.1.val.1.val =
          (adaptedFrameConjugation P Q h k Z.val.1.val.1).val + (D.val * Q.x.val - Q.x.val * D.val)
        rw [adaptedFrameConjugation_val_eq_of_matrix P Q h k U hU]
        exact hX
      · apply Subtype.ext
        change Z'.val.1.val.2.val =
          (adaptedFrameConjugation P Q h k Z.val.1.val.2).val + (D.val * Q.y.val - Q.y.val * D.val)
        rw [adaptedFrameConjugation_val_eq_of_matrix P Q h k U hU]
        exact hY
    · change Z'.val.2 = adaptedFrameTransition P Q h Z.val.2 + D.val *ᵥ Q.vector
      rw [← hU]
      exact hV
  let s := lineFramedGaugeQuotientEquivSlice P.x P.y P.commute P.vector e
    ⟨P.someWord, P.lastWord⟩
  let s' := lineFramedGaugeQuotientEquivSlice Q.x Q.y Q.commute Q.vector d
    ⟨Q.someWord, Q.lastWord⟩
  have hpQ : s.symm Z = Submodule.Quotient.mk Z.val := by
    apply s.injective
    rw [s.apply_symm_apply]
    exact (lineFramedGaugeQuotientEquivSlice_apply_mk P.x P.y P.commute P.vector e _
      Z.val).trans (lineFramedGaugeSliceProjection_restrict P.x P.y P.commute P.vector e _ Z) |>.symm
  have hqQ : s'.symm Z' = Submodule.Quotient.mk Z'.val := by
    apply s'.injective
    rw [s'.apply_symm_apply]
    exact (lineFramedGaugeQuotientEquivSlice_apply_mk Q.x Q.y Q.commute Q.vector d _
      Z'.val).trans (lineFramedGaugeSliceProjection_restrict Q.x Q.y Q.commute Q.vector d _ Z') |>.symm
  change s' (adaptedGaugeQuotientTransition P Q h k (s.symm Z)) = Z'
  apply s'.symm.injective
  have hz : (Submodule.Quotient.mk (g D) :
      lineFramedGaugeQuotient Q.x Q.y Q.commute Q.vector) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self g D)
  rw [s'.symm_apply_apply, hpQ, adaptedGaugeQuotientTransition_mk, hqQ, hsum,
    Submodule.Quotient.mk_add, hz, add_zero]

/-- Normalizing the same nested dual-number family in two adapted frames
gives the intrinsic tangent transition of the two normalized slices. -/
theorem adaptedGaugeSliceTransition_dualLifts (p : AdaptedDualLifts P) (q : AdaptedDualLifts Q)
    (h' : Big[Subtype.val p] = Big[Subtype.val q]) (k' : Small[Subtype.val p] = Small[Subtype.val q]) :
    adaptedGaugeSliceTransition P Q h k (adaptedDualLiftEquivSlice P p) =
      adaptedDualLiftEquivSlice Q q :=
  adaptedGaugeSliceTransition_of_dualMatrix P Q h k p q
    (adaptedFrameTransitionAsMatrix P Q h) (adaptedFrameTransitionAsMatrix p.val q.val h' : DualMat)
    (adaptedFrameTransitionAsMatrix_mulVec P Q h) (adaptedFrameTransitionAsMatrix_dualLifts_fst P Q h p q h')
    (adaptedFrameTransitionAsMatrix_mul_x p.val q.val h')
    (adaptedFrameTransitionAsMatrix_mul_y p.val q.val h')
    (adaptedFrameTransitionAsMatrix_mulVec_vector p.val q.val h')
    (adaptedFrameTransitionAsMatrix_dualLifts_logDerivative_mem_linePreserving P Q h k p q h' k')

end QtSelection.Geometry.NestedCommutator
