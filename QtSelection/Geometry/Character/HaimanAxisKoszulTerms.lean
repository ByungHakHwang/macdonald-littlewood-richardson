import QtSelection.Geometry.Character.MonomialFrobenius
import QtSelection.Geometry.Character.KoszulExterior
import QtSelection.Geometry.Character.CyclicDeterminant

/-!
# One-axis Koszul traces for the geometric Frobenius character

The termwise trace for a weighted permutation is the product of the
actual fibre trace and its one-axis exterior trace.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev orderedLabels (n : ℕ) : Type := OrderedLabel.{0} n

local notation "L" => orderedLabels μ.card
local notation "F" => monomialIsospectralFiberRing K μ

/-- The underlying vector space of the one-axis Koszul term in degree `r`. -/
abbrev monomialAxisKoszulTerm (r : ℕ) :=
  F ⊗[K] Koszul.grade K L r

section CoordinateMap

variable (R : Type) [CommRing R]

/-- The weighted permutation sends each coordinate basis vector to the basis vector of its new label. -/
def axisKoszulCoordinateMap (α : Type) [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) (w : R) : (α → R) →ₗ[R] α → R :=
  Matrix.toLin (Pi.basisFun R α) (Pi.basisFun R α) (w • (σ⁻¹).permMatrix R)

theorem axisKoszulCoordinateMap_apply (α : Type) [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) (w : R) (v : α → R) :
    axisKoszulCoordinateMap R α σ w v = w • (v ∘ σ.symm) := by
  rw [axisKoszulCoordinateMap, Matrix.toLin_eq_toLin', Matrix.toLin'_apply,
    Matrix.smul_mulVec, Matrix.permMatrix_mulVec, Equiv.Perm.inv_def]

theorem axisKoszulCoordinateMap_basis (α : Type) [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) (w : R) (i : α) :
    axisKoszulCoordinateMap R α σ w (Pi.basisFun R α i) = w • Pi.basisFun R α (σ i) := by
  rw [axisKoszulCoordinateMap_apply]
  congr 1
  ext j
  simp [Pi.basisFun_apply, Pi.single_apply, Equiv.symm_apply_eq]

end CoordinateMap

private theorem alternating_gradeTrace_weightedLabels (α : Type) [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) (w : K) :
    (∑ r ∈ Finset.range (Fintype.card α + 1), (-1 : K) ^ r *
      LinearMap.trace K (Koszul.grade K α r)
        (Koszul.gradeMap K α r (axisKoszulCoordinateMap K α σ w))) =
      (σ.partition.parts.map (fun r ↦ 1 - w ^ r)).prod := by
  rw [Koszul.alternating_gradeTrace_eq_det, axisKoszulCoordinateMap, LinearMap.toMatrix_toLin,
    det_one_sub_smul_permMatrix_partition]
  simp only [Equiv.Perm.parts_partition, Equiv.Perm.cycleType_inv, Equiv.Perm.support_inv]

/-- The combined torus and label action on the one-axis Koszul term. -/
def monomialAxisKoszulTermMap (hμ : 0 < μ.card) (a b : Kˣ) (axis : Bool)
    (σ : Equiv.Perm L) (r : ℕ) : monomialAxisKoszulTerm K μ r →ₗ[K] monomialAxisKoszulTerm K μ r :=
  TensorProduct.map
    (monomialIsospectralFiberTorusRepresentation K μ (a,b) *
      monomialIsospectralFiberLabelRepresentation K μ hμ σ)
    (Koszul.gradeMap K L r (axisKoszulCoordinateMap K L σ (CycleForm.pencilWeights (a : K) (b : K) axis)))

/-- The combined action on the actual fibre coordinates agrees with the
weighted permutation on the coordinates that index the exterior factors. -/
theorem monomialAxisKoszulCoordinate_equivariant (hμ : 0 < μ.card) (a b : Kˣ) (axis : Bool)
    (σ : Equiv.Perm L) (i : L) :
    (monomialIsospectralFiberTorusRepresentation K μ (a,b) *
      monomialIsospectralFiberLabelRepresentation K μ hμ σ)
        (monomialIsospectralFiberCoordinate K μ (i, axis)) =
      CycleForm.pencilWeights (a : K) (b : K) axis • monomialIsospectralFiberCoordinate K μ (σ i, axis) := by
  have h := monomialIsospectralFiberLabelRepresentation_eval K μ hμ σ (MvPolynomial.X (i, axis))
  simp only [MvPolynomial.rename_X, monomialIsospectralFiberEval, orderedChartFiberEval,
    MvPolynomial.aeval_X] at h
  change monomialIsospectralFiberScale K μ a b
    (monomialIsospectralFiberLabelRepresentation K μ hμ σ (monomialIsospectralFiberCoordinate K μ (i, axis))) = _
  rw [h, monomialIsospectralFiberScale_coordinate]

theorem monomialAxisKoszulTermTrace (hμ : 0 < μ.card) (a b : Kˣ) (axis : Bool)
    (σ : Equiv.Perm L) :
    (∑ r ∈ Finset.range (μ.card + 1), (-1 : K) ^ r *
      LinearMap.trace K (monomialAxisKoszulTerm K μ r) (monomialAxisKoszulTermMap K μ hμ a b axis σ r)) =
      LinearMap.trace K F
        (monomialIsospectralFiberTorusRepresentation K μ (a,b) *
          monomialIsospectralFiberLabelRepresentation K μ hμ σ) *
      (σ.partition.parts.map (fun r ↦ 1 - CycleForm.pencilWeights (a : K) (b : K) axis ^ r)).prod := by
  let hFinite : Module.Finite K F := monomialIsospectralFiberRing_finite K μ hμ
  let hFree : Module.Free K F := Module.Free.of_divisionRing K F
  let w := CycleForm.pencilWeights (a : K) (b : K) axis
  let f := axisKoszulCoordinateMap K L σ w
  let g : F →ₗ[K] F :=
    (monomialIsospectralFiberTorusRepresentation K μ (a,b) *
      monomialIsospectralFiberLabelRepresentation K μ hμ σ)
  let T := LinearMap.trace K F g
  have hc : Fintype.card L = μ.card := by simp
  have he := alternating_gradeTrace_weightedLabels K L σ w
  conv at he => lhs; rw [hc]
  have hTerm (r : ℕ) : LinearMap.trace K (monomialAxisKoszulTerm K μ r)
      (monomialAxisKoszulTermMap K μ hμ a b axis σ r) =
      T * LinearMap.trace K (Koszul.grade K L r) (Koszul.gradeMap K L r f) := by
    let E := Koszul.grade K L r
    let e : E →ₗ[K] E := Koszul.gradeMap K L r f
    have hF₁ : Module.Free K E := Module.Free.of_basis (Koszul.gradeBasis K L r)
    have hF₂ : Module.Finite K E := Module.Finite.of_basis (Koszul.gradeBasis K L r)
    have h := @LinearMap.trace_tensorProduct' K _ F _ _ E _ _ hFree hFinite hF₁ hF₂ g e
    change LinearMap.trace K (F ⊗[K] E) (TensorProduct.map g e) = _
    exact h
  calc
    _ = ∑ r ∈ Finset.range (μ.card + 1), (-1 : K) ^ r *
      (T * LinearMap.trace K (Koszul.grade K L r) (Koszul.gradeMap K L r f)) := by
        exact Finset.sum_congr rfl fun r _ ↦ congrArg ((-1 : K) ^ r * ·) (hTerm r)
    _ = T * (∑ r ∈ Finset.range (μ.card + 1), (-1 : K) ^ r *
      LinearMap.trace K (Koszul.grade K L r) (Koszul.gradeMap K L r f)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ mul_left_comm _ _ _
    _ = _ := by
      rw [he]
      have hParts : (@Equiv.Perm.partition L _ LinearOrder.toDecidableEq σ).parts = σ.partition.parts :=
        congrArg (fun d : DecidableEq L ↦ (@Equiv.Perm.partition L _ d σ).parts) (Subsingleton.elim _ _)
      exact congrArg (fun p : Multiset ℕ ↦ T * (p.map (fun r ↦ 1 - w ^ r)).prod) hParts


end QtSelection.Geometry.Character
