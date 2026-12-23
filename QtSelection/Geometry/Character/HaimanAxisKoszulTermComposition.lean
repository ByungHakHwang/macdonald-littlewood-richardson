import QtSelection.Geometry.Character.HaimanAxisKoszulAction

/-!
# Composition of the weighted one-axis Koszul term maps

The weighted coordinate permutations and the exterior powers are
functorial. Together with the commuting actions on the coefficient
fibre this gives the exact product-group rule on every term.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

variable (R ι : Type) [CommRing R] [Fintype ι] [LinearOrder ι]

@[simp]
theorem gradeMap_one (r : ℕ) : gradeMap R ι r 1 = 1 := by
  change gradeMap R ι r LinearMap.id = LinearMap.id
  rw [gradeMap, exteriorPower.map_id, LinearMap.toMatrix_id, Matrix.toLin_one]

theorem gradeMap_mul (r : ℕ) (f g : Module.End R (ι → R)) :
    gradeMap R ι r (f * g) = gradeMap R ι r f * gradeMap R ι r g := by
  let e := exteriorGradeBasis R ι r
  let b := gradeBasis R ι r
  change (Matrix.toLin b b) (LinearMap.toMatrix e e (exteriorPower.map r (f.comp g))) =
    ((Matrix.toLin b b) (LinearMap.toMatrix e e (exteriorPower.map r f))).comp
      ((Matrix.toLin b b) (LinearMap.toMatrix e e (exteriorPower.map r g)))
  rw [exteriorPower.map_comp, LinearMap.toMatrix_comp e e e, Matrix.toLin_mul b b b]

end QtSelection.Geometry.Koszul

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

section Coordinates

variable (R α : Type) [CommRing R] [Fintype α] [LinearOrder α]

@[simp]
theorem axisKoszulCoordinateMap_one : axisKoszulCoordinateMap R α 1 1 = 1 := by
  apply (Pi.basisFun R α).ext
  intro i
  change axisKoszulCoordinateMap R α 1 1 (Pi.basisFun R α i) = Pi.basisFun R α i
  rw [axisKoszulCoordinateMap_basis, one_smul]
  rfl

theorem axisKoszulCoordinateMap_mul (σ τ : Equiv.Perm α) (u v : R) :
    axisKoszulCoordinateMap R α (σ * τ) (u * v) =
      axisKoszulCoordinateMap R α σ u * axisKoszulCoordinateMap R α τ v := by
  apply (Pi.basisFun R α).ext
  intro i
  simp only [axisKoszulCoordinateMap_basis, Module.End.mul_apply, map_smul,
    Equiv.Perm.mul_apply, smul_smul]
  rw [mul_comm u v]

end Coordinates

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev compositionLabels (μ : YoungDiagram) := OrderedLabel.{0} μ.card
local notation "Labels" => compositionLabels μ

@[simp]
theorem monomialAxisKoszulTermMap_one (hμ : 0 < μ.card) (axis : Bool) (r : ℕ) :
    monomialAxisKoszulTermMap K μ hμ 1 1 axis 1 r = 1 := by
  have h : CycleForm.pencilWeights ((1 : Kˣ) : K) ((1 : Kˣ) : K) axis = 1 := by
    cases axis <;> rfl
  unfold monomialAxisKoszulTermMap
  rw [h, axisKoszulCoordinateMap_one, Koszul.gradeMap_one]
  change TensorProduct.map
    (monomialIsospectralFiberTorusRepresentation K μ 1 *
      monomialIsospectralFiberLabelRepresentation K μ hμ 1) 1 = 1
  rw [map_one, map_one, one_mul, TensorProduct.map_one]

theorem monomialAxisKoszulTermMap_mul (hμ : 0 < μ.card) (axis : Bool) (r : ℕ)
    (a b c d : Kˣ) (σ τ : Equiv.Perm Labels) :
    monomialAxisKoszulTermMap K μ hμ (a * c) (b * d) axis (σ * τ) r =
      monomialAxisKoszulTermMap K μ hμ a b axis σ r * monomialAxisKoszulTermMap K μ hμ c d axis τ r := by
  let Q := monomialIsospectralFiberTorusRepresentation K μ
  let P := monomialIsospectralFiberLabelRepresentation K μ hμ
  have hf : Q (a * c, b * d) * P (σ * τ) =
      (Q (a, b) * P σ) * (Q (c, d) * P τ) := by
    change Q ((a, b) * (c, d)) * P (σ * τ) = _
    rw [Q.map_mul, P.map_mul]
    have hx : Commute (Q (c, d)) (P σ) :=
      monomialIsospectralFiberTorus_comm_label K μ hμ c d σ
    calc
      _ = Q (a, b) * (Q (c, d) * P σ) * P τ := by simp only [mul_assoc]
      _ = Q (a, b) * (P σ * Q (c, d)) * P τ := by rw [hx.eq]
      _ = _ := by simp only [mul_assoc]
  have hw : CycleForm.pencilWeights ((a * c : Kˣ) : K) ((b * d : Kˣ) : K) axis =
      CycleForm.pencilWeights (a : K) (b : K) axis * CycleForm.pencilWeights (c : K) (d : K) axis := by
    cases axis <;> rfl
  unfold monomialAxisKoszulTermMap
  change TensorProduct.map (Q (a * c, b * d) * P (σ * τ))
      (Koszul.gradeMap K Labels r (axisKoszulCoordinateMap K Labels (σ * τ) _)) = _
  rw [hf, hw, axisKoszulCoordinateMap_mul, Koszul.gradeMap_mul, TensorProduct.map_mul]

end QtSelection.Geometry.Character
