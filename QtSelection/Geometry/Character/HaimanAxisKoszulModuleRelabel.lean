import QtSelection.Geometry.Character.HaimanAxisKoszulModuleComplex
import QtSelection.Geometry.Character.HaimanAxisKoszulAction
import QtSelection.Geometry.Character.KoszulLabelAction

/-!
# Pure relabelling in the categorical axis Koszul complexes
-/

noncomputable section


open CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev labels (n : ℕ) : Type := OrderedLabel.{0} n
local notation "L" => labels μ.card
local notation "F" => monomialIsospectralFiberRing K μ
private abbrev index (ν : YoungDiagram) : FerrersIndex.{0} ν.card := diagramFerrersIndex ν
local notation "D" => index μ

local instance : Algebra (CoordinateRing K (ferrersWords D)) K := monomialChartPointAlgebra K μ

/-- The permutation action on the fibre coefficient ring itself. -/
abbrev monomialAxisKoszulFiberRelabel (σ : Equiv.Perm L) : F →ₐ[K] F :=
  orderedChartFiberRelabel K D K σ

/-- The fibre axis equations are permuted by the relabelling. -/
theorem monomialAxisKoszulFiberRelabel_equations (axis : Bool) (σ : Equiv.Perm L) (i : L) :
    monomialAxisKoszulFiberRelabel K μ σ (Koszul.finEquations (monomialAxisKoszulEquations K μ axis) i) =
      Koszul.finEquations (monomialAxisKoszulEquations K μ axis) (σ i) := by
  exact orderedChartFiberRelabel_coordinate K D K σ (i, axis)

private theorem termMap_one_one (hμ : 0 < μ.card) (axis : Bool) (σ : Equiv.Perm L) (p : ℕ) :
    monomialAxisKoszulTermMap K μ hμ 1 1 axis σ p =
      TensorProduct.map (monomialAxisKoszulFiberRelabel K μ σ).toLinearMap
        (Koszul.gradeMap K L p (axisKoszulCoordinateMap K L σ 1)) := by
  have ht : monomialIsospectralFiberTorusRepresentation K μ (1,1) = 1 :=
    (monomialIsospectralFiberTorusRepresentation K μ).map_one
  have hw : CycleForm.pencilWeights (1 : K) 1 axis = 1 := by cases axis <;> rfl
  unfold monomialAxisKoszulTermMap
  change TensorProduct.map
    (monomialIsospectralFiberTorusRepresentation K μ (1,1) *
      monomialIsospectralFiberLabelRepresentation K μ hμ σ)
    (Koszul.gradeMap K L p (axisKoszulCoordinateMap K L σ (CycleForm.pencilWeights 1 1 axis))) = _
  rw [ht, one_mul, hw]
  rfl

/-- The term comparison identifies the actual label action with permuting
both coefficients and exterior factors in the scalar Koszul complex. -/
theorem monomialAxisKoszulModuleTermEquiv_relabel (hμ : 0 < μ.card) (axis : Bool)
    (σ : Equiv.Perm L) (p : ℕ) (z : monomialAxisKoszulTerm K μ p) :
    (monomialAxisKoszulModuleTermEquiv K μ axis p (monomialAxisKoszulTermMap K μ hμ 1 1 axis σ p z) :
      Koszul.grade F L p) =
      Koszul.gradeRelabel (monomialAxisKoszulFiberRelabel K μ σ) σ p
        (monomialAxisKoszulModuleTermEquiv K μ axis p z) := by
  rw [termMap_one_one]
  let f := monomialAxisKoszulFiberRelabel K μ σ
  let g := Koszul.gradeMap K L p (axisKoszulCoordinateMap K L σ 1)
  change Koszul.gradeBaseChangeEquiv F p (TensorProduct.map f.toLinearMap g z) =
    Koszul.gradeRelabel f σ p (Koszul.gradeBaseChangeEquiv F p z)
  have hSplit := TensorProduct.map_map (LinearMap.id : F →ₗ[K] F) g f.toLinearMap
    (LinearMap.id : Koszul.grade K L p →ₗ[K] Koszul.grade K L p) z
  simp only [LinearMap.id_comp, LinearMap.comp_id] at hSplit
  rw [← hSplit]
  let _ : DecidableEq L := LinearOrder.toDecidableEq
  have hm : ((σ⁻¹).permMatrix K).map (algebraMap K F) = (σ⁻¹).permMatrix F := by
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  unfold g axisKoszulCoordinateMap
  rw [one_smul, Koszul.gradeBaseChangeEquiv_mapGrade, Koszul.gradeBaseChangeEquiv_mapCoefficients]
  simp only [Koszul.gradeRelabel, axisKoszulCoordinateMap, one_smul, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  exact congrArg (fun M : Matrix L L F ↦
    Koszul.gradeMap F L p (Matrix.toLin (Pi.basisFun F L) (Pi.basisFun F L) M)
      (Koszul.gradeMapCoefficients f p (Koszul.gradeBaseChangeEquiv F p z))) hm

/-- The actual label action on the fibre complex is the scalar Koszul label action. -/
theorem monomialAxisKoszulModuleComplexIso_relabel (hμ : 0 < μ.card) (axis : Bool) (σ : Equiv.Perm L) :
    (monomialAxisKoszulAction K μ hμ 1 1 axis σ).toChainMap ≫ (monomialAxisKoszulModuleComplexIso K μ axis).hom =
      (monomialAxisKoszulModuleComplexIso K μ axis).hom ≫
        Koszul.scalarComplexRelabel K (monomialAxisKoszulEquations K μ axis)
          (monomialAxisKoszulFiberRelabel K μ σ) σ (monomialAxisKoszulFiberRelabel_equations K μ axis σ) := by
  ext p : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact monomialAxisKoszulModuleTermEquiv_relabel K μ hμ axis σ p z

end QtSelection.Geometry.Character
