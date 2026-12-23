import QtSelection.Geometry.Character.HaimanAxisKoszulZeroEquivariance
import QtSelection.Geometry.Character.HaimanAxisKoszulCriterion
import QtSelection.Geometry.Character.TanisakiVerticalAxisSupport
import QtSelection.Geometry.RowPolynomial.TanisakiFiber

/-!
# Schur support in degree zero of the vertical Koszul complex

The Koszul augmentation identifies degree-zero homology with the
vertical-zero fibre. It transports the weighted label trace and
therefore the Schur bound from the transposed diagram.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Column

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev orderedLabels (n : ℕ) : Type := OrderedLabel.{0} n

local notation "L" => orderedLabels μ.card
local notation "F" => monomialIsospectralFiberRing K μ
local notation "V" => monomialFiberVerticalZero K μ
local notation "J" => monomialFiberVerticalIdeal K μ
local notation "C₁" => monomialAxisKoszulComplex K μ true

private abbrev coordinates (axis : Bool) (i : L) :=
  monomialIsospectralFiberCoordinate K μ (i, axis)

private abbrev axisIdeal (axis : Bool) : Ideal F :=
  Ideal.span (Set.range (coordinates K μ axis))

private abbrev baseChange (r : ℕ) :
    monomialAxisKoszulTerm K μ r ≃ₗ[K] Koszul.grade F L r :=
  (Koszul.gradeBaseChangeEquiv (R := K) (ι := L) F r).restrictScalars K

private def axisAugmentation (axis : Bool) :
    monomialAxisKoszulTerm K μ 0 →ₗ[K] (F ⧸ axisIdeal K μ axis) :=
  ((Koszul.augmentation (coordinates K μ axis)).restrictScalars K).comp (baseChange K μ 0).toLinearMap

private theorem axisAugmentation_surjective (axis : Bool) :
    Function.Surjective (axisAugmentation K μ axis) :=
  (Koszul.augmentation_surjective (coordinates K μ axis)).comp (baseChange K μ 0).surjective

private theorem axis_boundaries_zero_eq_ker (axis : Bool) :
    (monomialAxisKoszulComplex K μ axis).boundaries 0 = LinearMap.ker (axisAugmentation K μ axis) := by
  ext x
  let e₀ := baseChange K μ 0
  let e₁ := baseChange K μ 1
  change (∃ z, e₀.symm (Koszul.gradeBoundary (coordinates K μ axis) 0 (e₁ z)) = x) ↔
    Koszul.augmentation (coordinates K μ axis) (e₀ x) = 0
  rw [← LinearMap.mem_ker, ← Koszul.range_gradeBoundary_eq_ker_augmentation]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨e₁ z, (e₀.eq_symm_apply.mp hz.symm).symm⟩,
    fun ⟨z, hz⟩ ↦ ⟨e₁.symm z, by rw [LinearEquiv.apply_symm_apply, hz, LinearEquiv.symm_apply_apply]⟩⟩

private def axisHomologyZeroEquiv (axis : Bool) :
    (monomialAxisKoszulComplex K μ axis).homology 0 ≃ₗ[K] (F ⧸ axisIdeal K μ axis) := by
  let C := monomialAxisKoszulComplex K μ axis
  let P : Submodule K (monomialAxisKoszulTerm K μ 0) := C.cycles 0
  let _ : AddCommGroup P := Submodule.addCommGroup (R := K) (M := monomialAxisKoszulTerm K μ 0) P
  let _ : Module K P := Submodule.module (R := K) (M := monomialAxisKoszulTerm K μ 0) P
  let f : P →ₗ[K] (F ⧸ axisIdeal K μ axis) := (axisAugmentation K μ axis).comp P.subtype
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := axisAugmentation_surjective K μ axis y
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩
  have hker : C.boundariesInCycles 0 = LinearMap.ker f := by
    rw [LinearChain.boundariesInCycles, axis_boundaries_zero_eq_ker, LinearMap.ker_comp]
  exact (Submodule.quotEquivOfEq (R := K) (M := P) _ _ hker).trans (f.quotKerEquivOfSurjective hf)

/-- The zero-th homology of the vertical Koszul complex is the quotient
by the vertical coordinate equations. -/
def monomialVerticalKoszulHomologyZeroEquiv : (C₁).homology 0 ≃ₗ[K] V :=
  axisHomologyZeroEquiv K μ true

local instance : AddCommGroup ((C₁).cycles 0) :=
  Submodule.addCommGroup (R := K) (M := monomialAxisKoszulTerm K μ 0) ((C₁).cycles 0)

local instance : Module K ((C₁).cycles 0) :=
  Submodule.module (R := K) (M := monomialAxisKoszulTerm K μ 0) ((C₁).cycles 0)

theorem monomialVerticalKoszulHomologyZeroEquiv_mk (z : (C₁).cycles 0) :
    monomialVerticalKoszulHomologyZeroEquiv K μ (Submodule.Quotient.mk z) =
      Ideal.Quotient.mk J (monomialAxisKoszulTermZeroEquiv K μ z.val) :=
  rfl

/-- The weighted label action on vertical degree-zero homology has the
trace of the corresponding action on the actual vertical-zero fibre. -/
theorem trace_monomialVerticalKoszulAction_homologyZero (hμ : 0 < μ.card)
    (a b : Kˣ) (σ : Equiv.Perm L) :
    LinearMap.trace K ((C₁).homology 0) ((monomialAxisKoszulAction K μ hμ a b true σ).onHomology 0) =
      LinearMap.trace K V ((monomialFiberVerticalZeroScale K μ a b).toLinearMap *
        (monomialFiberVerticalZeroRelabel K μ σ).toLinearMap) := by
  let e := monomialVerticalKoszulHomologyZeroEquiv K μ
  let A := monomialAxisKoszulAction K μ hμ a b true σ
  let g : Module.End K V := (monomialFiberVerticalZeroScale K μ a b).toLinearMap *
    (monomialFiberVerticalZeroRelabel K μ σ).toLinearMap
  have hComm : e.toLinearMap.comp (A.onHomology 0) = g.comp e.toLinearMap := by
    apply LinearMap.ext
    intro t
    refine Submodule.Quotient.induction_on _ t fun z ↦ ?_
    change e (Submodule.Quotient.mk (A.onCycles 0 z)) =
      monomialFiberVerticalZeroScale K μ a b (monomialFiberVerticalZeroRelabel K μ σ
        (e (Submodule.Quotient.mk z)))
    unfold e
    rw [monomialVerticalKoszulHomologyZeroEquiv_mk, monomialVerticalKoszulHomologyZeroEquiv_mk,
      monomialFiberVerticalZeroRelabel_mk_of_pos K μ hμ, monomialFiberVerticalZeroScale_mk]
    change Ideal.Quotient.mk J
        (monomialAxisKoszulTermZeroEquiv K μ (monomialAxisKoszulTermMap K μ hμ a b true σ 0 z.val)) =
      Ideal.Quotient.mk J (monomialFiberScaleRelabel K μ a b σ (monomialAxisKoszulTermZeroEquiv K μ z.val))
    exact congrArg (Ideal.Quotient.mk J) (monomialAxisKoszulTermZeroEquiv_action K μ hμ a b true σ z.val)
  have he : e.conj (A.onHomology 0) = g := by
    apply LinearMap.ext
    intro t
    have ht := DFunLike.congr_fun hComm (e.symm t)
    change e (A.onHomology 0 (e.symm t)) = g t
    exact ht.trans (congrArg g (e.apply_symm_apply t))
  rw [← LinearMap.trace_conj' (A.onHomology 0) e, he]

private abbrev parameterQ : QTFieldˣ := Units.mk0 qParameter qParameter_ne_zero
private abbrev parameterT : QTFieldˣ := Units.mk0 tParameter⁻¹ (inv_ne_zero tParameter_ne_zero)

theorem monomialAxisKoszulVerticalZeroFrobeniusCoordinates_eq (hμ : 0 < μ.card) :
    monomialAxisKoszulFrobeniusCoordinates μ hμ true 0 =
      monomialFiberVerticalZeroWeightedFrobeniusCoordinates μ parameterQ parameterT := by
  funext p
  let σ : Equiv.Perm L := Classical.choose
    (partition_surjective (α := L) ((monomialLabelPartitionEquiv QTField μ).symm p))
  have hp : monomialLabelPartitionEquiv QTField μ σ.partition = p :=
    (monomialLabelPartitionEquiv QTField μ).eq_symm_apply.mp
      (Classical.choose_spec (partition_surjective (α := L) ((monomialLabelPartitionEquiv QTField μ).symm p)))
  have hZ : partitionZ σ.partition = partitionZ p := by
    rw [← hp, monomialLabelPartitionEquiv, partitionDegreeCongr_partitionZ]
  have ht := monomialFiberVerticalZeroWeightedFrobeniusCoordinates_partition μ hμ parameterQ parameterT σ
  rw [hp, hZ] at ht
  change (partitionZ p : QTField)⁻¹ *
      LinearMap.trace QTField ((monomialAxisKoszulComplex QTField μ true).homology 0)
        ((monomialAxisKoszulAction QTField μ hμ parameterQ parameterT true σ).onHomology 0) = _
  rw [trace_monomialVerticalKoszulAction_homologyZero, ht]

/-- Flatness of the original ordered chart supplies the conjugate Schur
bound in degree zero of the actual vertical Koszul complex. -/
theorem monomialAxisKoszulVerticalZeroFrobenius_mem_upperSchurSpan {N : ℕ}
    [Module.Flat (CoordinateRing QTField (ferrersWords (diagramFerrersIndex μ)))
      (reducedOrderedChartRing QTField (diagramFerrersIndex μ))]
    (hμ : 0 < μ.card) (hN : μ.card ≤ N) :
    powerSumVectorExpansion N (monomialAxisKoszulFrobeniusCoordinates μ hμ true 0) ∈
      upperSchurSpan hN (μ.toPartition rfl).conjugate := by
  rw [monomialAxisKoszulVerticalZeroFrobeniusCoordinates_eq]
  have hμT : 0 < μ.transpose.card := by rwa [YoungDiagram.card_transpose]
  let _ : Module.Flat (CoordinateRing QTField (ferrersWords (diagramFerrersIndex μ.transpose.transpose)))
      (reducedOrderedChartRing QTField (diagramFerrersIndex μ.transpose.transpose)) := by
    rw [YoungDiagram.transpose_transpose]
    infer_instance
  exact monomialFiberVerticalZeroWeightedFrobenius_mem_upperSchurSpan μ hN hμ
    (RowPolynomials.tanisakiRelationsHold_of_chartFlat μ.transpose QTField hμT) parameterQ parameterT

end QtSelection.Geometry.Character
