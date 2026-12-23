import QtSelection.Geometry.Character.HaimanAxisKoszulComplex
import QtSelection.Geometry.Character.KoszulExteriorBaseChange
import QtSelection.Geometry.Character.KoszulExteriorDifferential

/-!
# Torus and label equivariance of the coordinate Koszul complex

The coefficient automorphism changes the equations by the same weighted
permutation acting on the exterior factors.
-/

noncomputable section

set_option maxRecDepth 1500

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev orderedLabels (n : ℕ) : Type := OrderedLabel.{0} n

local notation "L" => orderedLabels μ.card
local notation "F" => monomialIsospectralFiberRing K μ
local notation "T" => monomialAxisKoszulTerm K μ

/-- Apply the torus scaling and the label permutation to the actual fibre ring. -/
def monomialFiberScaleRelabel (a b : Kˣ) (σ : Equiv.Perm L) : F →ₐ[K] F := by
  let d : FerrersIndex.{0} μ.card := diagramFerrersIndex μ
  let _ : Algebra (CoordinateRing K (ferrersWords d)) K := monomialChartPointAlgebra K μ
  exact (monomialIsospectralFiberScale K μ a b).comp (orderedChartFiberRelabel K d K σ)

private theorem monomialFiberScaleRelabel_coordinate (hμ : 0 < μ.card) (a b : Kˣ)
    (axis : Bool) (σ : Equiv.Perm L) (i : L) :
    monomialFiberScaleRelabel K μ a b σ (monomialIsospectralFiberCoordinate K μ (i, axis)) =
      (CycleForm.pencilWeights (a : K) (b : K) axis) • monomialIsospectralFiberCoordinate K μ (σ i, axis) :=
  monomialAxisKoszulCoordinate_equivariant K μ hμ a b axis σ i

private abbrev baseChange (r : ℕ) : T r ≃ₗ[K] Koszul.grade F L r :=
  (Koszul.gradeBaseChangeEquiv (R := K) (ι := L) F r).restrictScalars K

private theorem map_weightedPermMatrix {α : Type} [LinearOrder α] (σ : Equiv.Perm α) (w : K) :
    (w • (σ⁻¹).permMatrix K).map (algebraMap K F) =
      (algebraMap K F w) • (σ⁻¹).permMatrix F := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  congr 1
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private theorem termMap_baseChange (hμ : 0 < μ.card) (a b : Kˣ) (axis : Bool)
    (σ : Equiv.Perm L) (r : ℕ) (z : T r) :
    baseChange K μ r (monomialAxisKoszulTermMap K μ hμ a b axis σ r z) =
      Koszul.gradeMap F L r
        (axisKoszulCoordinateMap F L σ (algebraMap K F (CycleForm.pencilWeights (a : K) (b : K) axis)))
        (Koszul.gradeMapCoefficients (monomialFiberScaleRelabel K μ a b σ) r (baseChange K μ r z)) := by
  let w := CycleForm.pencilWeights (a : K) (b : K) axis
  let f := monomialFiberScaleRelabel K μ a b σ
  let g := Koszul.gradeMap K L r (axisKoszulCoordinateMap K L σ w)
  let e := baseChange K μ r
  change e (TensorProduct.map f.toLinearMap g z) = _
  have hSplit := TensorProduct.map_map (LinearMap.id : F →ₗ[K] F) g f.toLinearMap
    (LinearMap.id : Koszul.grade K L r →ₗ[K] Koszul.grade K L r) z
  simp only [LinearMap.id_comp, LinearMap.comp_id] at hSplit
  rw [← hSplit]
  change Koszul.gradeBaseChangeEquiv F r
    (TensorProduct.map LinearMap.id g (TensorProduct.map f.toLinearMap LinearMap.id z)) = _
  unfold g axisKoszulCoordinateMap
  rw [Koszul.gradeBaseChangeEquiv_mapGrade, Koszul.gradeBaseChangeEquiv_mapCoefficients]
  exact congrArg (fun M : Matrix L L F ↦
    Koszul.gradeMap F L r (Matrix.toLin (Pi.basisFun F L) (Pi.basisFun F L) M)
      (Koszul.gradeMapCoefficients f r (baseChange K μ r z))) (map_weightedPermMatrix K μ σ w)

private theorem weightedCoordinate_covector (hμ : 0 < μ.card) (a b : Kˣ) (axis : Bool)
    (σ : Equiv.Perm L) :
    (Koszul.coordinateCovector (fun i : L ↦ monomialIsospectralFiberCoordinate K μ (i, axis))).comp
      (axisKoszulCoordinateMap F L σ (algebraMap K F (CycleForm.pencilWeights (a : K) (b : K) axis))) =
        Koszul.coordinateCovector (monomialFiberScaleRelabel K μ a b σ ∘
          fun i : L ↦ monomialIsospectralFiberCoordinate K μ (i, axis)) := by
  apply (Pi.basisFun F L).ext
  intro i
  rw [LinearMap.comp_apply, axisKoszulCoordinateMap_basis, map_smul,
    Koszul.coordinateCovector_apply_basis, Koszul.coordinateCovector_apply_basis]
  rw [smul_eq_mul, ← Algebra.smul_def]
  exact (monomialFiberScaleRelabel_coordinate K μ hμ a b axis σ i).symm

/-- Toroidal scaling and relabelling act by chain endomorphisms on the
actual one-axis coordinate Koszul complex. -/
def monomialAxisKoszulAction (hμ : 0 < μ.card) (a b : Kˣ) (axis : Bool) (σ : Equiv.Perm L) :
    (monomialAxisKoszulComplex K μ axis).Action where
  term := monomialAxisKoszulTermMap K μ hμ a b axis σ
  commute p z := by
    let c (i : L) := monomialIsospectralFiberCoordinate K μ (i, axis)
    let f := monomialFiberScaleRelabel K μ a b σ
    let w := CycleForm.pencilWeights (a : K) (b : K) axis
    let g := axisKoszulCoordinateMap F L σ (algebraMap K F w)
    let D := (monomialAxisKoszulComplex K μ axis).differential p
    let B := monomialAxisKoszulTermMap K μ hμ a b axis σ
    have hD (z : T (p + 1)) : baseChange K μ p (D z) =
        Koszul.gradeBoundary c p (baseChange K μ (p + 1) z) := by
      change baseChange K μ p ((baseChange K μ p).symm _) = _
      exact LinearEquiv.apply_symm_apply _ _
    have hB (r : ℕ) (z : T r) : baseChange K μ r (B r z) =
        Koszul.gradeMap F L r g (Koszul.gradeMapCoefficients f r (baseChange K μ r z)) :=
      termMap_baseChange K μ hμ a b axis σ r z
    change D (B (p + 1) z) = B p (D z)
    apply (baseChange K μ p).injective
    rw [hD, hB, hB, hD, Koszul.gradeMapCoefficients_gradeBoundary]
    exact Koszul.gradeBoundary_gradeMap_of_covector (f ∘ c) c p g
      (weightedCoordinate_covector K μ hμ a b axis σ) _

end QtSelection.Geometry.Character
