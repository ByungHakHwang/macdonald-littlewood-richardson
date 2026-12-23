import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedTraceTransition
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedExactComplex
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicGaugeQuotient

/-!
# The framed tangent complex on overlaps of adapted charts
-/

noncomputable section

namespace QtSelection.Geometry.NestedCommutator

open MonomialChart MonomialChart.Representable
open QuadraticChart (Plane)

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {e : Option ι → ℕ × ℕ} {d : Option κ → ℕ × ℕ}
  (P : AdaptedNestedPoint R e) (Q : AdaptedNestedPoint R d)

local notation "bigIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint P))
local notation "smallIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint P))
local notation "moment[" P "]" => lineMoment (AdaptedNestedPoint.x P) (AdaptedNestedPoint.y P)
local notation "gauge[" P "]" => lineFramedGaugeLinear (AdaptedNestedPoint.x P)
  (AdaptedNestedPoint.y P) (AdaptedNestedPoint.commute P) (AdaptedNestedPoint.vector P)

variable (h : bigIdeal[P] = bigIdeal[Q]) (k : smallIdeal[P] = smallIdeal[Q])

local notation "u" => adaptedFrameTransition P Q h
local notation "a" => adaptedFrameConjugation P Q h k
local notation "pairTransition" => LinearEquiv.prodCongr (AlgEquiv.toLinearEquiv a) (AlgEquiv.toLinearEquiv a)

/-- The linearized commutator kernels agree under conjugation on a chart
overlap. -/
def adaptedMomentKernelTransition :
    LinearMap.ker moment[P] ≃ₗ[R] LinearMap.ker moment[Q] :=
  (pairTransition).ofSubmodules _ _ (by
    have hmem (p : linePreserving (R := R) (ι := ι) × linePreserving (R := R) (ι := ι)) :
        pairTransition p ∈ LinearMap.ker moment[Q] ↔ p ∈ LinearMap.ker moment[P] := by
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      change lineMoment Q.x Q.y (a p.1, a p.2) = 0 ↔ lineMoment P.x P.y p = 0
      rw [lineMoment_adaptedFrameConjugation P Q h k p.1 p.2]
      exact (matrixFrameConjugation u).toLinearEquiv.map_eq_zero_iff
    apply Submodule.ext
    intro z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hmem v).2 hv
    · intro hz
      obtain ⟨v, rfl⟩ := (pairTransition).surjective z
      exact ⟨v, (hmem v).1 hz, rfl⟩)

@[simp] theorem adaptedMomentKernelTransition_val (z : LinearMap.ker moment[P]) :
    (adaptedMomentKernelTransition P Q h k z).val = (a z.val.1, a z.val.2) :=
  rfl

/-- The submodules of linearized commutators agree under conjugation. -/
def adaptedMomentImageTransition :
    LinearMap.range moment[P] ≃ₗ[R] LinearMap.range moment[Q] :=
  (matrixFrameConjugation u).toLinearEquiv.ofSubmodules _ _ (by
    apply Submodule.ext
    intro z
    constructor
    · rintro ⟨v, ⟨p, rfl⟩, rfl⟩
      exact ⟨pairTransition p, lineMoment_adaptedFrameConjugation P Q h k p.1 p.2⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨p, rfl⟩ := (pairTransition).surjective v
      exact ⟨moment[P] p, LinearMap.mem_range_self _ _,
        (lineMoment_adaptedFrameConjugation P Q h k p.1 p.2).symm⟩)

@[simp] theorem adaptedMomentImageTransition_val (z : LinearMap.range moment[P]) :
    (adaptedMomentImageTransition P Q h k z).val = matrixFrameConjugation u z.val :=
  rfl

/-- Transport the commuting matrix directions and the vector direction. -/
def adaptedFramedDirectionTransition :
    (LinearMap.ker moment[P] × (Option ι → R)) ≃ₗ[R]
      (LinearMap.ker moment[Q] × (Option κ → R)) :=
  (adaptedMomentKernelTransition P Q h k).prodCongr u

theorem adaptedFramedDirectionTransition_gauge (H : linePreserving (R := R) (ι := ι)) :
    adaptedFramedDirectionTransition P Q h k (gauge[P] H) = gauge[Q] (a H) := by
  have hcov := lineFramedGaugeLinear_adaptedFrameConjugation P Q h k H
  dsimp only at hcov
  apply Prod.ext
  · apply Subtype.ext
    exact (congrArg Prod.fst hcov).symm
  · exact (congrArg Prod.snd hcov).symm

/-- The quotient by infinitesimal changes of frame is independent of the
adapted presentation. -/
def adaptedGaugeQuotientTransition :
    lineFramedGaugeQuotient P.x P.y P.commute P.vector ≃ₗ[R]
      lineFramedGaugeQuotient Q.x Q.y Q.commute Q.vector :=
  Submodule.Quotient.equiv _ _ (adaptedFramedDirectionTransition P Q h k) (by
    apply Submodule.ext
    intro z
    constructor
    · rintro ⟨v, ⟨H, rfl⟩, rfl⟩
      exact ⟨a H, (adaptedFramedDirectionTransition_gauge P Q h k H).symm⟩
    · rintro ⟨H, rfl⟩
      obtain ⟨J, rfl⟩ := (a).surjective H
      exact ⟨gauge[P] J, LinearMap.mem_range_self _ _,
        adaptedFramedDirectionTransition_gauge P Q h k J⟩)

@[simp] theorem adaptedGaugeQuotientTransition_mk
    (z : LinearMap.ker moment[P] × (Option ι → R)) :
    adaptedGaugeQuotientTransition P Q h k (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (adaptedFramedDirectionTransition P Q h k z) := rfl

/-- The normalized tangent slices use the same quotient of commuting
directions by infinitesimal changes of frame. -/
def adaptedGaugeSliceTransition : AdaptedDirectionSlice P ≃ₗ[R] AdaptedDirectionSlice Q :=
  ((lineFramedGaugeQuotientEquivSlice P.x P.y P.commute P.vector e
    ⟨P.someWord, P.lastWord⟩).symm.trans (adaptedGaugeQuotientTransition P Q h k)).trans
    (lineFramedGaugeQuotientEquivSlice Q.x Q.y Q.commute Q.vector d ⟨Q.someWord, Q.lastWord⟩)

private theorem adaptedGaugeSplitEquiv_snd (z : FramedDirections P) :
    (adaptedGaugeSplitEquiv P z).2 =
      lineFramedGaugeSliceProjection P.x P.y P.commute P.vector e ⟨P.someWord, P.lastWord⟩ z := by
  apply Subtype.ext
  rfl

theorem adaptedGaugeSliceTransition_splitSnd (z : FramedDirections P) :
    adaptedGaugeSliceTransition P Q h k (adaptedGaugeSplitEquiv P z).2 =
      (adaptedGaugeSplitEquiv Q (adaptedFramedDirectionTransition P Q h k z)).2 := by
  rw [adaptedGaugeSplitEquiv_snd P, adaptedGaugeSplitEquiv_snd Q,
    ← lineFramedGaugeQuotientEquivSlice_apply_mk, ← lineFramedGaugeQuotientEquivSlice_apply_mk]
  simp only [adaptedGaugeSliceTransition, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    adaptedGaugeQuotientTransition_mk]

local notation "smallQuotient[" P "]" => Plane (R := R) ⧸ smallIdeal[P]
local notation "smallTransport" => AlgEquiv.toLinearEquiv (Ideal.quotientEquivAlgOfEq R k)

/-- Transport of the intrinsic test module along the smaller quotient
algebra isomorphism. -/
def adaptedCanonicalTestTransition :
    (Module.Dual R smallQuotient[P] × R) ≃ₗ[R] (Module.Dual R smallQuotient[Q] × R) :=
  (LinearEquiv.arrowCongr smallTransport (LinearEquiv.refl R R)).prodCongr (LinearEquiv.refl R R)

theorem adaptedCanonicalTestTransition_apply (C : linePreserving (R := R) (ι := ι)) :
    adaptedCanonicalTestTransition P Q k (canonicalLineMomentTest P C) =
      canonicalLineMomentTest Q (a C) := by
  apply Prod.ext
  · apply LinearMap.ext
    intro z
    have hc := quotientTraceFunctional_adaptedFrameConjugation P Q h k C
      ((smallTransport).symm z)
    change (canonicalLineMomentTest P C).1 ((smallTransport).symm z) =
      (canonicalLineMomentTest Q (a C)).1 z
    change (canonicalLineMomentTest Q (a C)).1 (smallTransport ((smallTransport).symm z)) =
      (canonicalLineMomentTest P C).1 ((smallTransport).symm z) at hc
    rw [LinearEquiv.apply_symm_apply] at hc
    exact hc.symm
  · exact (lineScalar_adaptedFrameConjugation P Q h k C).symm

/-- The canonical test kernels on an overlap are identified by conjugation. -/
def adaptedTestKernelTransition :
    LinearMap.ker (canonicalLineMomentTest P) ≃ₗ[R] LinearMap.ker (canonicalLineMomentTest Q) :=
  (a).toLinearEquiv.ofSubmodules _ _ (by
    have hmem (C : linePreserving (R := R) (ι := ι)) :
        a C ∈ LinearMap.ker (canonicalLineMomentTest Q) ↔
          C ∈ LinearMap.ker (canonicalLineMomentTest P) := by
      rw [LinearMap.mem_ker, LinearMap.mem_ker, ← adaptedCanonicalTestTransition_apply P Q h k]
      exact (adaptedCanonicalTestTransition P Q k).map_eq_zero_iff
    apply Submodule.ext
    intro C
    constructor
    · rintro ⟨D, hD, rfl⟩
      exact (hmem D).2 hD
    · intro hC
      obtain ⟨D, rfl⟩ := (a).surjective C
      exact ⟨D, (hmem D).1 hC, rfl⟩)

@[simp] theorem adaptedTestKernelTransition_val (C : LinearMap.ker (canonicalLineMomentTest P)) :
    (adaptedTestKernelTransition P Q h k C).val = a C.val :=
  rfl

theorem adaptedMomentToTestKernel_transition
    (C D : linePreserving (R := R) (ι := ι)) :
    adaptedTestKernelTransition P Q h k (adaptedMomentToTestKernel P (C, D)) =
      adaptedMomentToTestKernel Q (a C, a D) := by
  apply Subtype.ext
  apply Subtype.ext
  change matrixFrameConjugation u (lineMoment P.x P.y (C, D)) =
    lineMoment Q.x Q.y (a C, a D)
  exact (lineMoment_adaptedFrameConjugation P Q h k C D).symm

/-- The first summand of the residual splitting represents the actual
kernel in larger adapted coordinates. -/
theorem adaptedResidualSplitEquiv_symm_residual (z : AdaptedResidualLine P) :
    (adaptedResidualSplitEquiv P).symm (z, 0) = adaptedLargeCoordinateEquiv P z.val := by
  apply (adaptedResidualSplitEquiv P).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change z = (adaptedResidualLineEquivScalar P).symm (adaptedResidualLineEquivScalar P z)
    exact ((adaptedResidualLineEquivScalar P).symm_apply_apply z).symm
  · rw [adaptedResidualSplitEquiv_snd P]
    exact (LinearMap.mem_ker.mp z.prop).symm

theorem adaptedResidualSplitEquiv_transition_inl (z : AdaptedResidualLine P) :
    u ((adaptedResidualSplitEquiv P).symm (z, 0)) =
      (adaptedResidualSplitEquiv Q).symm (adaptedResidualLineTransition P Q h k z, 0) := by
  rw [adaptedResidualSplitEquiv_symm_residual P, adaptedResidualSplitEquiv_symm_residual Q]
  exact adaptedFrameTransition_residualLine P Q h k z

theorem adaptedResidualSplitEquiv_transition_snd (z : Option ι → R) :
    (adaptedResidualSplitEquiv Q (u z)).2 = smallTransport (adaptedResidualSplitEquiv P z).2 := by
  obtain ⟨p, rfl⟩ := (adaptedLargeCoordinateEquiv P).surjective z
  rw [adaptedFrameTransition_coordinates, adaptedResidualSplitEquiv_snd Q,
    adaptedResidualSplitEquiv_snd P]
  exact adaptedResidualQuotient_transport P Q h k p

end QtSelection.Geometry.NestedCommutator
