import QtSelection.Geometry.Character.HaimanAxisLocalTorTransfer
import QtSelection.Geometry.Character.KoszulTrace

/-!
# Scalar extension of the monomial-fibre character

An algebra equivalence on actual monomial fibres that transports the labelled
coordinates also transports the combined torus and label trace. The
Frobenius coordinates therefore commute with such scalar extension.
-/

noncomputable section

open AlgebraicGeometry MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

/-- The trace of the label permutation followed by coordinate scaling on
the actual ordered fibre at a monomial point. -/
def monomialFiberWeightedTrace (K : Type u) [Field K] (D : YoungDiagram) (hD : 0 < D.card)
    (a b : Kˣ) (σ : Equiv.Perm (OrderedLabel.{u} D.card)) : K :=
  LinearMap.trace K (monomialIsospectralFiberRing K D)
    (monomialIsospectralFiberTorusRepresentation K D (a, b) *
      monomialIsospectralFiberLabelRepresentation K D hD σ)

variable (K : Type u) [Field K] [Algebra QTField K] (D : YoungDiagram)

private abbrev fiberLabels (_ : Type u) (d : ℕ) := OrderedLabel.{u} d

local notation "L₀" => OrderedLabel D.card
local notation "Lₖ" => fiberLabels K D.card
local notation "F₀" => monomialIsospectralFiberRing QTField D
local notation "Fₖ" => monomialIsospectralFiberRing K D

local instance monomialPointAlg (k : Type*) [Field k] (D : YoungDiagram) :
    Algebra (CoordinateRing k (ferrersWords (diagramFerrersIndex D))) k :=
  monomialChartPointAlgebra k D

private abbrev scaleRelabel {k : Type*} [Field k] (D : YoungDiagram)
    (a b : kˣ) (σ : Equiv.Perm (fiberLabels k D.card)) :=
  (monomialIsospectralFiberScale k D a b).comp
    (orderedChartFiberRelabel k (diagramFerrersIndex D) k σ)

private theorem scaleRelabel_coordinate {k : Type*} [Field k] (D : YoungDiagram)
    (a b : kˣ) (σ : Equiv.Perm (fiberLabels k D.card))
    (i : fiberLabels k D.card × Bool) :
    scaleRelabel D a b σ (monomialIsospectralFiberCoordinate k D i) =
      CycleForm.pencilWeights (a : k) (b : k) i.2 •
        monomialIsospectralFiberCoordinate k D (σ i.1, i.2) := by
  simp only [scaleRelabel, AlgHom.comp_apply, orderedChartFiberRelabel_coordinate,
    monomialIsospectralFiberScale_coordinate]

/-- A labelled algebra base change identifies the torus and permutation trace
on the extended fibre with the scalar extension of the original trace. -/
theorem monomialFiberWeightedTrace_eq_baseChange (hD : 0 < D.card)
    (l : L₀ ≃ Lₖ) (e : K ⊗[QTField] F₀ ≃ₐ[K] Fₖ)
    (hCoord : ∀ i : L₀ × Bool,
      e (1 ⊗ₜ[QTField] monomialIsospectralFiberCoordinate QTField D i) =
        monomialIsospectralFiberCoordinate K D (l i.1, i.2))
    (a b : QTFieldˣ) (aK bK : Kˣ)
    (ha : (aK : K) = algebraMap QTField K (a : QTField))
    (hb : (bK : K) = algebraMap QTField K (b : QTField))
    (σ : Equiv.Perm L₀) :
    monomialFiberWeightedTrace K D hD aK bK (l.permCongr σ) =
      algebraMap QTField K (monomialFiberWeightedTrace QTField D hD a b σ) := by
  let f₀ := scaleRelabel D a b σ
  let fK := scaleRelabel D aK bK (l.permCongr σ)
  let e₀ : F₀ →ₐ[QTField] Fₖ :=
    (e.toAlgHom.restrictScalars QTField).comp Algebra.TensorProduct.includeRight
  have hEval :
      (e₀.comp f₀).comp (monomialIsospectralFiberEval QTField D) =
        ((fK.restrictScalars QTField).comp e₀).comp (monomialIsospectralFiberEval QTField D) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, orderedChartFiberEval, aeval_X]
    change e (1 ⊗ₜ[QTField] f₀ (monomialIsospectralFiberCoordinate QTField D i)) =
      fK (e (1 ⊗ₜ[QTField] monomialIsospectralFiberCoordinate QTField D i))
    rw [hCoord, scaleRelabel_coordinate, scaleRelabel_coordinate, ← TensorProduct.smul_tmul]
    have hScalar (c : QTField) : c • (1 : K) = algebraMap QTField K c := by
      rw [Algebra.smul_def, mul_one]
    rw [hScalar, TensorProduct.tmul_eq_smul_one_tmul, map_smul, hCoord]
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    congr 1
    cases i.2 <;> simp [CycleForm.pencilWeights, ha, hb]
  have hOnRight (x : F₀) : e (1 ⊗ₜ[QTField] f₀ x) = fK (e (1 ⊗ₜ[QTField] x)) := by
    obtain ⟨p, rfl⟩ := monomialIsospectralFiberEval_surjective QTField D x
    exact DFunLike.congr_fun hEval p
  have hComm : e.toLinearEquiv.toLinearMap.comp (f₀.toLinearMap.baseChange K) =
      fK.toLinearMap.comp e.toLinearEquiv.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    change e ((f₀.toLinearMap.baseChange K) (r ⊗ₜ[QTField] x)) = fK (e (r ⊗ₜ[QTField] x))
    rw [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply]
    have htmul (y : F₀) : r ⊗ₜ[QTField] y = r • ((1 : K) ⊗ₜ[QTField] y) :=
      TensorProduct.tmul_eq_smul_one_tmul r y
    rw [htmul (f₀ x), htmul x]
    simpa only [map_smul] using congrArg (fun v : Fₖ ↦ r • v) (hOnRight x)
  have hConj : e.toLinearEquiv.conj (f₀.toLinearMap.baseChange K) = fK.toLinearMap := by
    rw [LinearEquiv.conj_apply, hComm, LinearMap.comp_assoc]
    simp
  let _ : Module.Finite QTField F₀ := monomialIsospectralFiberRing_finite QTField D hD
  change LinearMap.trace K Fₖ fK.toLinearMap = algebraMap QTField K
    (LinearMap.trace QTField F₀ f₀.toLinearMap)
  rw [← hConj, LinearMap.trace_conj', LinearMap.trace_baseChange]

private instance : Infinite QTField :=
  Infinite.of_injective (algebraMap ℚ QTField) (algebraMap ℚ QTField).injective

/-- The geometric Frobenius coordinates commute with a coordinate-preserving
base-change identification of monomial isospectral fibres. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_baseChange [Infinite K] [CharZero K]
    (hD : 0 < D.card) (l : L₀ ≃ Lₖ) (e : K ⊗[QTField] F₀ ≃ₐ[K] Fₖ)
    (hCoord : ∀ i : L₀ × Bool,
      e (1 ⊗ₜ[QTField] monomialIsospectralFiberCoordinate QTField D i) =
        monomialIsospectralFiberCoordinate K D (l i.1, i.2))
    (a b : QTFieldˣ) (aK bK : Kˣ)
    (ha : (aK : K) = algebraMap QTField K (a : QTField))
    (hb : (bK : K) = algebraMap QTField K (b : QTField)) :
    monomialIsospectralFiberFrobeniusCoordinates K D hD (aK : K) (bK : K) =
      fun r ↦ algebraMap QTField K
        (monomialIsospectralFiberFrobeniusCoordinates QTField D hD (a : QTField) (b : QTField) r) := by
  funext r
  obtain ⟨σ, hσ⟩ := partition_surjective (α := L₀) ((monomialLabelPartitionEquiv QTField D).symm r)
  have hIndex : monomialLabelPartitionEquiv QTField D σ.partition = r :=
    (congrArg (monomialLabelPartitionEquiv QTField D) hσ).trans (Equiv.apply_symm_apply _ _)
  have hCast : monomialLabelPartitionEquiv K D (l.permCongr σ).partition =
      monomialLabelPartitionEquiv QTField D σ.partition := by
    apply Nat.Partition.ext
    simpa only [monomialLabelPartitionEquiv, partitionDegreeCongr_parts] using
      partition_parts_permCongr l σ
  have hz : partitionZ (l.permCongr σ).partition = partitionZ σ.partition := by
    simpa only [monomialLabelPartitionEquiv, partitionDegreeCongr_partitionZ] using
      congrArg partitionZ hCast
  rw [← hIndex, ← hCast, monomialIsospectralFiberFrobeniusCoordinates_partition, hCast,
    monomialIsospectralFiberFrobeniusCoordinates_partition, hz]
  change _ * monomialFiberWeightedTrace K D hD aK bK (l.permCongr σ) = algebraMap QTField K
    (_ * monomialFiberWeightedTrace QTField D hD a b σ)
  rw [monomialFiberWeightedTrace_eq_baseChange K D hD l e hCoord a b aK bK ha hb,
    map_mul, map_inv₀, map_natCast]

/-- Suppose that the isospectral projection is flat over `QTField`. In any extension of this field
whose actual monomial fibre is identified by scalar extension, the Frobenius coordinates of that
fibre are the images of the modified Macdonald coordinates. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_mapped_modifiedMacdonaldCoords_of_baseChange
    [Infinite K] [CharZero K] (hD : 0 < D.card) [Flat (isospectralToHilbert QTField hD)]
    (l : L₀ ≃ Lₖ) (e : K ⊗[QTField] F₀ ≃ₐ[K] Fₖ)
    (hCoord : ∀ i : L₀ × Bool,
      e (1 ⊗ₜ[QTField] monomialIsospectralFiberCoordinate QTField D i) =
        monomialIsospectralFiberCoordinate K D (l i.1, i.2))
    (a b : Kˣ) (ha : (a : K) = algebraMap QTField K qParameter)
    (hb : (b : K) = algebraMap QTField K tParameter⁻¹)
    {N : ℕ} (hN : D.card ≤ N) :
    monomialIsospectralFiberFrobeniusCoordinates K D hD (a : K) (b : K) =
      fun r ↦ algebraMap QTField K
        (modifiedMacdonaldCoords hN (D.toPartition rfl) r) := by
  rw [monomialIsospectralFiberFrobeniusCoordinates_eq_baseChange K D hD l e hCoord
    (Units.mk0 qParameter qParameter_ne_zero)
    (Units.mk0 tParameter⁻¹ (inv_ne_zero tParameter_ne_zero)) a b ha hb]
  funext r
  exact congrArg (fun f : D.card.Partition → QTField ↦ algebraMap QTField K (f r))
    (monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_flat D hD hN)

end QtSelection.Geometry.Character
