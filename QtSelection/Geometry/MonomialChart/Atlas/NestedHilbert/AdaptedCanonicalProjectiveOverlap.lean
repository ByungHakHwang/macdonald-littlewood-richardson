import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedCanonicalProjective
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedOverlapComplex
import QtSelection.Algebra.SplitProjectiveComplexNaturality
import QtSelection.Algebra.QuotientLineNaturality

/-!
# Intrinsic overlap of the projective nested determinant
-/

noncomputable section

-- The unused section variable check searches each proof term without a
-- cache. It is a large part of the elaboration time of this module.
set_option linter.unusedSectionVars false

open Module
open scoped TensorProduct

namespace QtSelection.Algebra

private theorem transportExteriorDualProjective {R H H' L L' : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [Module.Finite R H] [Module.Projective R H]
    [AddCommGroup H'] [Module R H'] [Module.Finite R H'] [Module.Projective R H']
    [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L'] (n : ℕ)
    (w : H ≃ₗ[R] H') (u : L ≃ₗ[R] L') (c : ⋀[R]^n H ≃ₗ[R] L) (c' : ⋀[R]^n H' ≃ₗ[R] L')
    (h : ∀ z, c' (exteriorMapEquiv n w z) = u (c z)) (x : ⋀[R]^n (Dual R H)) :
    ((exteriorDualEquivOfFiniteProjective R H' n).trans c'.symm.dualMap)
        (exteriorPower.map n w.symm.dualMap.toLinearMap x) =
      u.symm.dualMap (((exteriorDualEquivOfFiniteProjective R H n).trans c.symm.dualMap) x) := by
  apply LinearMap.ext
  intro a
  obtain ⟨z, rfl⟩ := ((exteriorMapEquiv n w).trans c').surjective a
  have ht : u.symm (c' (exteriorMapEquiv n w z)) = c z := by
    rw [h, LinearEquiv.symm_apply_apply]
  change exteriorPower.pairingDual R H' n (exteriorMapEquiv n w.symm.dualMap x)
      (c'.symm (c' (exteriorMapEquiv n w z))) =
    exteriorPower.pairingDual R H n x (c.symm (u.symm (c' (exteriorMapEquiv n w z))))
  rw [LinearEquiv.symm_apply_apply, ht, LinearEquiv.symm_apply_apply]
  exact exteriorPairingDual_natural n w x z

end QtSelection.Algebra

namespace QtSelection.Geometry.NestedCommutator

open MonomialChart QuadraticChart QtSelection.Algebra

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e)

local notation "Slice" => AdaptedDirectionSlice P
local notation "SmallSize" => Fintype.card ι
local notation "LargeSize" => (1 + Fintype.card ι)
local notation "TopDegree" => (2 * (1 + Fintype.card ι))

section Overlap

open MonomialChart.Representable

variable {d : Option ι → ℕ × ℕ} (Q : AdaptedNestedPoint R d)

local notation "Big[" T "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint T))
local notation "Small[" T "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint T))
local notation "Ker[" T "]" => LinearMap.ker
  (lineMoment (AdaptedNestedPoint.x T) (AdaptedNestedPoint.y T))
local notation "Img[" T "]" => LinearMap.ker (canonicalLineMomentTest T)

local instance projectiveOverlapFirstMomentKernelGroup : AddCommGroup ↥Ker[P] := (Ker[P]).addCommGroup
local instance projectiveOverlapSecondMomentKernelGroup : AddCommGroup ↥Ker[Q] := (Ker[Q]).addCommGroup
local instance projectiveOverlapFirstTestKernelGroup : AddCommGroup ↥Img[P] := (Img[P]).addCommGroup
local instance projectiveOverlapSecondTestKernelGroup : AddCommGroup ↥Img[Q] := (Img[Q]).addCommGroup
local instance projectiveOverlapFirstSliceGroup : AddCommGroup ↥(AdaptedDirectionSlice P) :=
  (AdaptedDirectionSlice P).addCommGroup
local instance projectiveOverlapSecondSliceGroup : AddCommGroup ↥(AdaptedDirectionSlice Q) :=
  (AdaptedDirectionSlice Q).addCommGroup

variable (hLarge : Big[P] = Big[Q]) (hSmall : Small[P] = Small[Q])

local notation "Conj" => AlgEquiv.toLinearEquiv (adaptedFrameConjugation P Q hLarge hSmall)
local notation "BigTrans" => adaptedFrameTransition P Q hLarge
local notation "SmallTrans" => AlgEquiv.toLinearEquiv (Ideal.quotientEquivAlgOfEq R hSmall)
local notation "KerTrans" => adaptedMomentKernelTransition P Q hLarge hSmall
local notation "ImgTrans" => adaptedTestKernelTransition P Q hLarge hSmall
local notation "SliceTrans" => adaptedGaugeSliceTransition P Q hLarge hSmall
local notation "ResidualTrans" => adaptedResidualLineTransition P Q hLarge hSmall

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 2500 in
/-- Equal pairs of ideals give the same tangent determinant under the
canonical frame and quotient transitions over any coefficient ring. -/
theorem adaptedTangentDeterminantProjective_natural (z : ⋀[R]^TopDegree Slice) :
    adaptedTangentDeterminantProjective Q (exteriorPower.map TopDegree (SliceTrans).toLinearMap z) =
      TensorProduct.map (exteriorPower.map LargeSize (BigTrans).toLinearMap)
        (exteriorPower.map SmallSize (SmallTrans).symm.dualMap.toLinearMap)
        (adaptedTangentDeterminantProjective P z) := by
  let _ : Module.Finite R Ker[P] := (adaptedMomentKernel_finite_projective P).1
  let _ : Module.Projective R Ker[P] := (adaptedMomentKernel_finite_projective P).2
  let _ : Module.Finite R Ker[Q] := (adaptedMomentKernel_finite_projective Q).1
  let _ : Module.Projective R Ker[Q] := (adaptedMomentKernel_finite_projective Q).2
  let _ : Module.Finite R Img[P] := (canonicalTestKernel_finite_projective P).1
  let _ : Module.Projective R Img[P] := (canonicalTestKernel_finite_projective P).2
  let _ : Module.Finite R Img[Q] := (canonicalTestKernel_finite_projective Q).1
  let _ : Module.Projective R Img[Q] := (canonicalTestKernel_finite_projective Q).2
  let _ : Module.Finite R Slice := (adaptedSlice_finite_projective P).1
  let _ : Module.Projective R Slice := (adaptedSlice_finite_projective P).2
  let _ : Module.Finite R (AdaptedDirectionSlice Q) := (adaptedSlice_finite_projective Q).1
  let _ : Module.Projective R (AdaptedDirectionSlice Q) := (adaptedSlice_finite_projective Q).2
  have hcard := parabolic_card_ge_large (ι := ι)
  unfold adaptedTangentDeterminantProjective
  dsimp only
  refine splitProjectiveComplexDeterminant_natural_of_exact
    canonicalParabolicBasis canonicalParabolicBasis canonicalFramingBasis canonicalFramingBasis
    (canonicalSmallBasis P) (canonicalSmallBasis Q)
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk P x).2.1)
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk Q x).2.1)
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk P x).1)
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk Q x).1)
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk P x).2.2)
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk Q x).2.2)
    (by omega) (by omega) (by omega) Conj KerTrans ImgTrans BigTrans SmallTrans SliceTrans
    (adaptedMomentSplitEquiv P) (adaptedMomentSplitEquiv Q)
    (adaptedTestSplitEquiv P) (adaptedTestSplitEquiv Q)
    (adaptedGaugeSplitEquiv P) (adaptedGaugeSplitEquiv Q) ?_ ?_ ?_ ?_ ?_ ?_ z
  · intro x
    rw [(LinearEquiv.symm_apply_eq _).mpr (adaptedMomentSplitEquiv_apply_kernel P x).symm,
      (LinearEquiv.symm_apply_eq _).mpr (adaptedMomentSplitEquiv_apply_kernel Q (KerTrans x)).symm]
    rfl
  · rintro ⟨x, y⟩
    simp only [adaptedMomentSplitEquiv_snd]
    exact adaptedMomentToTestKernel_transition P Q hLarge hSmall x y
  · intro x
    rw [(LinearEquiv.symm_apply_eq _).mpr (adaptedTestSplitEquiv_apply_kernel P x).symm,
      (LinearEquiv.symm_apply_eq _).mpr (adaptedTestSplitEquiv_apply_kernel Q (ImgTrans x)).symm]
    rfl
  · intro x
    simp only [adaptedTestSplitEquiv_snd]
    exact adaptedCanonicalTestTransition_apply P Q hLarge hSmall x
  · intro x
    rw [(LinearEquiv.symm_apply_eq _).mpr (adaptedGaugeSplitEquiv_apply_gauge P x).symm,
      (LinearEquiv.symm_apply_eq _).mpr (adaptedGaugeSplitEquiv_apply_gauge Q (Conj x)).symm]
    exact adaptedFramedDirectionTransition_gauge P Q hLarge hSmall x
  · exact adaptedGaugeSliceTransition_splitSnd P Q hLarge hSmall

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 2500 in
/-- The cotangent determinant and the dual residual kernel are identified
by the same map under the intrinsic transitions of a pair of ideals. -/
theorem adaptedCotangentDeterminantProjective_natural (x : ⋀[R]^TopDegree (Dual R Slice)) :
    adaptedCotangentDeterminantProjective Q
      (exteriorPower.map TopDegree (SliceTrans).symm.dualMap.toLinearMap x) =
      (ResidualTrans).symm.dualMap (adaptedCotangentDeterminantProjective P x) := by
  let bP := (Basis.singleton (Fin 1) R).map (adaptedResidualLineEquivScalar P).symm
  let bQ := (Basis.singleton (Fin 1) R).map (adaptedResidualLineEquivScalar Q).symm
  let tP := adaptedTangentDeterminantProjective P
  let tQ := adaptedTangentDeterminantProjective Q
  let qP := splitQuotientLineEquiv bP (canonicalSmallBasis P) (adaptedResidualSplitEquiv P)
  let qQ := splitQuotientLineEquiv bQ (canonicalSmallBasis Q) (adaptedResidualSplitEquiv Q)
  let cP := tP.trans qP
  let cQ := tQ.trans qQ
  let D := exteriorMapEquiv TopDegree SliceTrans
  have h (z : ⋀[R]^TopDegree Slice) : cQ (D z) = ResidualTrans (cP z) := by
    have hq := DFunLike.congr_fun
      (splitQuotientLineEquiv_natural bP bQ (canonicalSmallBasis P) (canonicalSmallBasis Q)
        (adaptedResidualSplitEquiv P) (adaptedResidualSplitEquiv Q) ResidualTrans BigTrans SmallTrans
        (adaptedResidualSplitEquiv_transition_inl P Q hLarge hSmall)
        (adaptedResidualSplitEquiv_transition_snd P Q hLarge hSmall)) (tP z)
    exact (congrArg qQ (adaptedTangentDeterminantProjective_natural P Q hLarge hSmall z)).trans hq.symm
  let _ : Module.Finite R Slice := (adaptedSlice_finite_projective P).1
  let _ : Module.Projective R Slice := (adaptedSlice_finite_projective P).2
  let _ : Module.Finite R (AdaptedDirectionSlice Q) := (adaptedSlice_finite_projective Q).1
  let _ : Module.Projective R (AdaptedDirectionSlice Q) := (adaptedSlice_finite_projective Q).2
  exact transportExteriorDualProjective TopDegree SliceTrans ResidualTrans cP cQ h x

end Overlap

end QtSelection.Geometry.NestedCommutator
