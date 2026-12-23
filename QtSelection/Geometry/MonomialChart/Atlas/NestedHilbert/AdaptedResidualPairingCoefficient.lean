import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedCanonicalProjective
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedComplexBaseChange
import QtSelection.Algebra.QuotientLineCoefficient
import QtSelection.Algebra.SplitProjectiveComplexCoefficient

/-!
# Scalar transport of the canonical-residual pairing of adapted nested points
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Geometry.NestedCommutator

open MonomialChart MonomialChart.Representable QuadraticChart QtSelection.Algebra

/-- The top exterior class of a basis goes to the class of the basis of images. -/
private theorem topExteriorBasis_coefficient {R₀ A₀ M N : Type*} [CommRing R₀] [CommRing A₀]
    [Algebra R₀ A₀] [AddCommGroup M] [Module R₀ M] [AddCommGroup N] [Module R₀ N] [Module A₀ N]
    [IsScalarTower R₀ A₀ N] {n : ℕ} (b : Basis (Fin n) R₀ M) (b' : Basis (Fin n) A₀ N)
    (u : M →ₗ[R₀] N) (h : ∀ j, u (b j) = b' j) :
    exteriorCoefficientMap (A := A₀) n u (topExteriorBasis b ()) = topExteriorBasis b' () := by
  rw [topExteriorBasis_apply, topExteriorBasis_apply, exteriorCoefficientMap_ιMulti]
  exact congrArg _ (funext h)

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]
  {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e)

local notation "P'" => AdaptedNestedPoint.map P (algebraMap R A)
local notation "Slice[" Q "]" => AdaptedDirectionSlice Q
local notation "SmallSize" => Fintype.card ι
local notation "LargeSize" => (1 + Fintype.card ι)
local notation "TopDegree" => (2 * (1 + Fintype.card ι))
local notation "ParSize" => Fintype.card ((Option ι × ι) ⊕ Unit)
local notation "Small[" Q "]" => Plane (R := _) ⧸
  Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint Q))
local notation "uV" => LinearMap.compLeft (Algebra.linearMap R A) (Option ι)
local notation "uW" => AlgHom.toLinearMap (adaptedSmallQuotientCoefficientMap (S := A) P)
local notation "hW" => adaptedSmallQuotientCoefficientMap_isBaseChange (S := A) P
local notation "uH" => adaptedSliceCoefficientMap (S := A) P
local notation "hH" => adaptedSliceCoefficientMap_isBaseChange (S := A) P
local notation "uL" => adaptedResidualLineCoefficientMap (S := A) P
local notation "uPar" => linePreservingCoefficientMap (R := R) (S := A) (ι := ι)
local notation "uKer" => adaptedMomentKernelCoefficientMap (S := A) P
local notation "uImg" => adaptedTestKernelCoefficientMap (S := A) P
local notation "extMap" => exteriorCoefficientMap (A := A)
local notation "Ker[" Q "]" => LinearMap.ker (lineMoment (AdaptedNestedPoint.x Q) (AdaptedNestedPoint.y Q))
local notation "Img[" Q "]" => LinearMap.ker (canonicalLineMomentTest Q)

local instance residualPairingFirstMomentGroup : AddCommGroup ↥Ker[P] := (Ker[P]).addCommGroup
local instance residualPairingSecondMomentGroup : AddCommGroup ↥Ker[P'] := (Ker[P']).addCommGroup
local instance residualPairingFirstTestGroup : AddCommGroup ↥Img[P] := (Img[P]).addCommGroup
local instance residualPairingSecondTestGroup : AddCommGroup ↥Img[P'] := (Img[P']).addCommGroup
local instance residualPairingFirstFramedGroup : AddCommGroup (FramedDirections P) :=
  inferInstanceAs (AddCommGroup (↥Ker[P] × (Option ι → R)))
local instance residualPairingSecondFramedGroup : AddCommGroup (FramedDirections (P')) :=
  inferInstanceAs (AddCommGroup (↥Ker[P'] × (Option ι → A)))
local instance residualPairingFirstSliceGroup : AddCommGroup ↥(AdaptedDirectionSlice P) :=
  (AdaptedDirectionSlice P).addCommGroup
local instance residualPairingSecondSliceGroup : AddCommGroup ↥(AdaptedDirectionSlice (P')) :=
  (AdaptedDirectionSlice (P')).addCommGroup

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 2500 in
/-- The adapted tangent determinant commutes with arbitrary coefficient
extension. Its moment, test, and gauge maps commute under the canonical
coefficient maps on the actual kernels and quotients. -/
theorem adaptedTangentDeterminantProjective_coefficient (z : ⋀[R]^TopDegree Slice[P]) :
    adaptedTangentDeterminantProjective (P') (extMap TopDegree (uH) z) =
      tensorCoefficientMap (A := A) (extMap LargeSize (uV)) (extMap SmallSize (hW).toDual)
        (adaptedTangentDeterminantProjective P z) := by
  let _ : Module.Finite R Ker[P] := (adaptedMomentKernel_finite_projective P).1
  let _ : Module.Projective R Ker[P] := (adaptedMomentKernel_finite_projective P).2
  let _ : Module.Finite A Ker[P'] := (adaptedMomentKernel_finite_projective (P')).1
  let _ : Module.Projective A Ker[P'] := (adaptedMomentKernel_finite_projective (P')).2
  let _ : Module.Finite R Img[P] := (canonicalTestKernel_finite_projective P).1
  let _ : Module.Projective R Img[P] := (canonicalTestKernel_finite_projective P).2
  let _ : Module.Finite A Img[P'] := (canonicalTestKernel_finite_projective (P')).1
  let _ : Module.Projective A Img[P'] := (canonicalTestKernel_finite_projective (P')).2
  let _ : Module.Finite R Slice[P] := (adaptedSlice_finite_projective P).1
  let _ : Module.Projective R Slice[P] := (adaptedSlice_finite_projective P).2
  let _ : Module.Finite A Slice[P'] := (adaptedSlice_finite_projective (P')).1
  let _ : Module.Projective A Slice[P'] := (adaptedSlice_finite_projective (P')).2
  let _ : Module.Finite R Small[P] := Module.Finite.of_basis (canonicalSmallBasis P)
  let _ : Module.Free R Small[P] := Module.Free.of_basis (canonicalSmallBasis P)
  have hcard := parabolic_card_ge_large (ι := ι)
  unfold adaptedTangentDeterminantProjective
  dsimp only
  have key := splitProjectiveComplexDeterminant_coefficient_of_exact (R := R) (A := A)
    (p := ParSize) (k := ParSize + LargeSize) (i := ParSize - LargeSize)
    (v := LargeSize) (w := SmallSize) (h := TopDegree)
    canonicalParabolicBasis canonicalParabolicBasis canonicalFramingBasis canonicalFramingBasis
    (canonicalSmallBasis P) (canonicalSmallBasis (P'))
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk P x).2.1)
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk (P') x).2.1)
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk P x).1)
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk (P') x).1)
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk P x).2.2)
    (fun x ↦ by simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk (P') x).2.2)
    (by omega) (by omega) (by omega) (uPar) (uKer) (uImg) (uV) (hW).toDual (uH)
    (topExteriorBasis_coefficient _ _ _ fun j ↦ by
      simpa only [canonicalParabolicBasis, Basis.reindex_apply] using
        linePreservingBasis_coefficient (R := R) (S := A)
          ((Fintype.equivFin ((Option ι × ι) ⊕ Unit)).symm j))
    (linePreservingCoefficientMap_isBaseChange (R := R) (S := A) (ι := ι))
    (adaptedMomentKernelCoefficientMap_isBaseChange (S := A) P)
    (adaptedTestKernelCoefficientMap_isBaseChange (S := A) P)
    ((IsBaseChange.linearMap R A).finitePow (Option ι))
    (hW).dual (hH)
    (adaptedMomentSplitEquiv P) (adaptedMomentSplitEquiv (P'))
    (adaptedTestSplitEquiv P) (adaptedTestSplitEquiv (P'))
    (adaptedGaugeSplitEquiv P) (adaptedGaugeSplitEquiv (P'))
    (adaptedMomentSplitEquiv_symm_inl_coefficient (S := A) P)
    (fun z ↦ (adaptedMomentSplitEquiv_snd_coefficient (S := A) P z).symm)
    (adaptedTestSplitEquiv_symm_inl_coefficient (S := A) P)
    (fun z ↦ (adaptedTestSplitEquiv_snd_coefficient (S := A) P z).symm)
    (fun x ↦ by
      rw [(LinearEquiv.symm_apply_eq _).mpr (adaptedGaugeSplitEquiv_apply_gauge P x).symm,
        (LinearEquiv.symm_apply_eq _).mpr (adaptedGaugeSplitEquiv_apply_gauge (P') ((uPar) x)).symm]
      exact lineFramedGaugeLinear_coefficient (S := A) P x)
    (fun z ↦ (congrArg Prod.snd (adaptedGaugeSplitEquiv_coefficient (S := A) P z)).symm) z
  with_reducible_and_instances exact key

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 2500 in
/-- The canonical-residual evaluation of an adapted nested family commutes
with arbitrary extension of coefficients. The tangent determinant transports
the cotangent determinant against the embedded residual line. -/
theorem adaptedCanonicalResidualPairing_coefficient
    (x : ⋀[R]^TopDegree (Dual R Slice[P])) (y : AdaptedResidualLine P) :
    adaptedCotangentDeterminantProjective (P') (extMap TopDegree (hH).toDual x) ((uL) y) =
      algebraMap R A (adaptedCotangentDeterminantProjective P x y) := by
  let _ : Module.Finite R Slice[P] := (adaptedSlice_finite_projective P).1
  let _ : Module.Projective R Slice[P] := (adaptedSlice_finite_projective P).2
  let _ : Module.Finite A Slice[P'] := (adaptedSlice_finite_projective (P')).1
  let _ : Module.Projective A Slice[P'] := (adaptedSlice_finite_projective (P')).2
  let bL := (Basis.singleton (Fin 1) R).map (adaptedResidualLineEquivScalar P).symm
  let bL' := (Basis.singleton (Fin 1) A).map (adaptedResidualLineEquivScalar (P')).symm
  let q := adaptedResidualSplitEquiv P
  let q' := adaptedResidualSplitEquiv (P')
  let a := splitQuotientLineEquiv bL (canonicalSmallBasis P) q
  let a' := splitQuotientLineEquiv bL' (canonicalSmallBasis (P')) q'
  let c := (adaptedTangentDeterminantProjective P).trans a
  let c' := (adaptedTangentDeterminantProjective (P')).trans a'
  have hq (z : AdaptedResidualLine P × (Plane (R := R) ⧸ P.smallerPoint.toOperators.ideal)) :
      (uV) (q.symm z) = q'.symm ((uL) z.1, (uW) z.2) := by
    apply q'.injective
    rw [LinearEquiv.apply_symm_apply]
    have hp := adaptedResidualSplitEquiv_coefficient (S := A) P (q.symm z)
    change q' ((uV) (q.symm z)) = ((uL).prodMap (uW)) (q (q.symm z)) at hp
    rw [LinearEquiv.apply_symm_apply] at hp
    exact hp
  have hc (z : ⋀[R]^TopDegree Slice[P]) : c' (extMap TopDegree (uH) z) = (uL) (c z) := by
    change a' (adaptedTangentDeterminantProjective (P') (extMap TopDegree (uH) z)) =
      (uL) (a (adaptedTangentDeterminantProjective P z))
    exact (congrArg a' (adaptedTangentDeterminantProjective_coefficient P z)).trans
      (splitQuotientLineEquiv_coefficient bL bL' (canonicalSmallBasis P) (canonicalSmallBasis (P'))
        q q' (uL) (uV) (uW) (hW) hq (adaptedTangentDeterminantProjective P z))
  have key := exteriorDualResidualPairing_coefficient (hH) TopDegree (uL) c c' hc x y
  unfold adaptedCotangentDeterminantProjective
  with_reducible_and_instances exact key

end QtSelection.Geometry.NestedCommutator
