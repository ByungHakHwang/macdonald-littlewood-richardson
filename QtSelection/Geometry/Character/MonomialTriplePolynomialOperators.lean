import QtSelection.Geometry.Character.MonomialTriplePolynomialTor
import QtSelection.Geometry.Character.MonomialTriplePolynomialMatrix

/-!
# Simultaneous polynomial and fibre actions at the monomial triple
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Punctual Koszul

set_option quotPrecheck false

section Polynomial

variable {K ι : Type} [CommRing K] (π : Equiv.Perm ι) (w : ι → Kˣ)

/-- A permutation of variables and a unit weight for each variable define
an automorphism of the polynomial algebra. -/
def weightedVariableAlgEquiv : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ C (w i : K) * X (π i))
    (aeval fun i ↦ C (↑(w (π.symm i))⁻¹ : K) * X (π.symm i))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
        Equiv.apply_symm_apply, AlgHom.id_apply]
      rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
        Equiv.symm_apply_apply, AlgHom.id_apply]
      rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul])

/-- The automorphism sends a variable to its weighted relabelled variable. -/
@[simp]
theorem weightedVariableAlgEquiv_X (i : ι) :
    weightedVariableAlgEquiv π w (X i) = C (w i : K) * X (π i) :=
  aeval_X _ _

end Polynomial

section NativeFibre

variable (K : Type) [Field K] (D : YoungDiagram)
variable (s t : Kˣ)

local notation "B" => monomialIsospectralFiberRing K D

private theorem monomialFibrePolynomialScale_comp_inv :
    (monomialIsospectralFiberScale K D s t).comp (monomialIsospectralFiberScale K D s⁻¹ t⁻¹) =
      AlgHom.id K B := by
  let : Algebra (CoordinateRing K (ferrersWords (diagramFerrersIndex D))) K := monomialChartPointAlgebra K D
  apply orderedChartFiberAlgHom_ext K (diagramFerrersIndex D) K
  rintro ⟨i, b⟩
  change monomialIsospectralFiberScale K D s t
      (monomialIsospectralFiberScale K D s⁻¹ t⁻¹ (monomialIsospectralFiberCoordinate K D (i, b))) = _
  rw [monomialIsospectralFiberScale_coordinate, map_smul, monomialIsospectralFiberScale_coordinate, smul_smul]
  cases b <;> simp [CycleForm.pencilWeights]

private def monomialFibrePolynomialScaleEquiv : B ≃ₐ[K] B :=
  AlgEquiv.ofAlgHom (monomialIsospectralFiberScale K D s t) (monomialIsospectralFiberScale K D s⁻¹ t⁻¹)
    (monomialFibrePolynomialScale_comp_inv K D s t)
    (by simpa only [inv_inv] using monomialFibrePolynomialScale_comp_inv K D s⁻¹ t⁻¹)

private def monomialFibrePolynomialRelabelEquiv (σ : Equiv.Perm (OrderedLabel.{0} D.card)) :
    B ≃ₐ[K] B := by
  let : Algebra (CoordinateRing K (ferrersWords (diagramFerrersIndex D))) K := monomialChartPointAlgebra K D
  let relabel := orderedChartFiberRelabel K (diagramFerrersIndex D) K
  have h (τ : Equiv.Perm (OrderedLabel.{0} D.card)) :
      (relabel τ).comp (relabel τ.symm) = AlgHom.id K B := by
    apply orderedChartFiberAlgHom_ext K (diagramFerrersIndex D) K
    rintro ⟨i, j⟩
    simp only [relabel, AlgHom.comp_apply, orderedChartFiberRelabel_coordinate,
      Equiv.apply_symm_apply, AlgHom.id_apply]
  exact AlgEquiv.ofAlgHom (relabel σ) (relabel σ.symm) (h σ) (h σ.symm)

/-- The scale-after-relabel automorphism of a native monomial fibre, including the empty fibre. -/
private def monomialFibrePolynomialEquiv (σ : Equiv.Perm (OrderedLabel.{0} D.card)) : B ≃ₐ[K] B :=
  (monomialFibrePolynomialRelabelEquiv K D σ).trans (monomialFibrePolynomialScaleEquiv K D s t)

private theorem monomialFibrePolynomialEquiv_coordinate
    (σ : Equiv.Perm (OrderedLabel.{0} D.card)) (i : OrderedLabel.{0} D.card) (j : Bool) :
    monomialFibrePolynomialEquiv K D s t σ (monomialIsospectralFiberCoordinate K D (i, j)) =
      CycleForm.pencilWeights (s : K) (t : K) j • monomialIsospectralFiberCoordinate K D (σ i, j) := by
  let : Algebra (CoordinateRing K (ferrersWords (diagramFerrersIndex D))) K := monomialChartPointAlgebra K D
  change monomialIsospectralFiberScale K D s t
      (orderedChartFiberRelabel K (diagramFerrersIndex D) K σ (monomialIsospectralFiberCoordinate K D (i, j))) = _
  rw [orderedChartFiberRelabel_coordinate, monomialIsospectralFiberScale_coordinate]

end NativeFibre

variable (K : Type) [Field K] {n m : ℕ}
variable (s t : Kˣ) (g : OrderedMatchingPerm.{0} n m)

local notation "r" => 2 * (n + m)
local notation "P" => MvPolynomial (Fin (2 * (n + m))) K
local notation "ξ" => orderedLabelCoordinateEquivFin.{0} (n + m)

/-- The scale-after-relabel automorphism of the polynomial coordinate ring
of the ordered triple. -/
def monomialTriplePolynomialEquiv : P ≃ₐ[K] P :=
  weightedVariableAlgEquiv (orderedTripleEquationPerm g)
    (monomialTriplePolynomialAxisWeight K (n := n) (m := m) s t)

/-- This automorphism uses the actual coordinate permutation and plane-axis weights. -/
theorem monomialTriplePolynomialEquiv_X (i : Fin r) :
    monomialTriplePolynomialEquiv K s t g (X i) =
      C (monomialTriplePolynomialAxisWeight K (n := n) (m := m) s t i : K) * X (orderedTripleEquationPerm g i) :=
  weightedVariableAlgEquiv_X _ _ _

private theorem monomialTripleEquationPerm_coordinate (i : OrderedLabel.{0} (n + m)) (j : Bool) :
    orderedTripleEquationPerm g (ξ (i, j)) = ξ (orderedTripleLabelBlock g i, j) := by
  simp [orderedTripleEquationPerm, Equiv.permCongr_apply]

private theorem monomialLabelOfCardEquiv_cast {j : ℕ} (D : YoungDiagram) (hD : D.card = j) (i : OrderedLabel.{0} j) :
    monomialLabelOfCardEquiv D hD i = Equiv.ulift.symm (Fin.cast hD.symm i.down) := by
  subst j
  rfl

attribute [local instance] monomialTripleBaseChangeFibreInputRing monomialTripleBaseChangeFibreInputAlgebra
  monomialTripleBaseChangeFibreTripleRing monomialTripleBaseChangeFibreTripleAlgebra

section Inputs

variable (D E : YoungDiagram) (hD : D.card = n) (hE : E.card = m)
local notation "F₁" => monomialIsospectralFiberRing K D
local notation "F₂" => monomialIsospectralFiberRing K E
local notation "V" => F₁ ⊗[K] F₂
local notation "a" => monomialOrderedInputEvaluationCoordinates K D E hD hE

/-- The input automorphism is the tensor of the two native fibre
scale-after-relabel automorphisms. -/
def monomialTriplePolynomialInputEquiv : V ≃ₐ[K] V :=
  Algebra.TensorProduct.congr
    (monomialFibrePolynomialEquiv K D s t ((monomialLabelOfCardEquiv D hD).permCongr g.1))
    (monomialFibrePolynomialEquiv K E s t ((monomialLabelOfCardEquiv E hE).permCongr g.2))

private theorem monomialInputCoordinate_apply (i : OrderedLabel.{0} (n + m)) (j : Bool) :
    a (ξ (i, j)) =
      orderedAppend
        (fun z ↦ monomialIsospectralFiberCoordinate K D (monomialLabelOfCardEquiv D hD z, j) ⊗ₜ[K] (1 : F₂))
        (fun z ↦ (1 : F₁) ⊗ₜ[K] monomialIsospectralFiberCoordinate K E (monomialLabelOfCardEquiv E hE z, j)) i := by
  unfold monomialOrderedInputEvaluationCoordinates
  simp only [Equiv.symm_apply_apply, monomialLabelOfCardEquiv_cast]
  rfl

private theorem monomialTripleLabelBlock_consecutive (i : OrderedLabel.{0} n ⊕ OrderedLabel.{0} m) :
    orderedTripleLabelBlock g (orderedLabelConsecutiveEquiv n m i) =
      orderedLabelConsecutiveEquiv n m (Equiv.Perm.sumCongr g.1 g.2 i) := by
  simp [orderedTripleLabelBlock, Equiv.permCongr_apply]

/-- The input evaluation intertwines the polynomial and input fibre automorphisms. -/
theorem monomialTriplePolynomialInputEquiv_eval (p : P) :
    aeval a (monomialTriplePolynomialEquiv K s t g p) =
      monomialTriplePolynomialInputEquiv K s t g D E hD hE (aeval a p) := by
  suffices he : (aeval a).comp (monomialTriplePolynomialEquiv K s t g).toAlgHom =
      (monomialTriplePolynomialInputEquiv K s t g D E hD hE).toAlgHom.comp (aeval a) from
    DFunLike.congr_fun he p
  apply MvPolynomial.algHom_ext
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := (ξ).surjective k
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, monomialTriplePolynomialEquiv_X, map_mul,
    aeval_X, aeval_C, ← Algebra.smul_def, monomialTripleEquationPerm_coordinate, monomialInputCoordinate_apply]
  have hw : (monomialTriplePolynomialAxisWeight K (n := n) (m := m) s t (ξ (i, j)) : K) =
      CycleForm.pencilWeights (s : K) (t : K) j := by
    unfold monomialTriplePolynomialAxisWeight
    rw [Equiv.symm_apply_apply]
    cases j <;> rfl
  rw [hw]
  obtain ⟨v, rfl⟩ := (orderedLabelConsecutiveEquiv n m).surjective i
  rw [monomialTripleLabelBlock_consecutive]
  cases v with
  | inl l =>
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, orderedLabelConsecutiveEquiv_inl,
      orderedAppend_castAdd (i := l), orderedAppend_castAdd (i := g.1 l),
      monomialTriplePolynomialInputEquiv, Algebra.TensorProduct.congr_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.map_tmul, map_one, monomialFibrePolynomialEquiv_coordinate,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, TensorProduct.smul_tmul']
  | inr l =>
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, orderedLabelConsecutiveEquiv_inr,
      orderedAppend_natAdd (j := l), orderedAppend_natAdd (j := g.2 l),
      monomialTriplePolynomialInputEquiv, Algebra.TensorProduct.congr_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.map_tmul, map_one, monomialFibrePolynomialEquiv_coordinate,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, TensorProduct.tmul_smul]

end Inputs

section Output

variable (F : YoungDiagram) (hF : F.card = n + m)

local notation "F₃" => monomialIsospectralFiberRing K F
local notation "b" => monomialOrderedOutputEvaluationCoordinates (n := n) (m := m) K F hF

/-- The output automorphism uses the induced block permutation of the
output labels and the same two plane-axis weights. -/
def monomialTriplePolynomialOutputEquiv : F₃ ≃ₐ[K] F₃ :=
  monomialFibrePolynomialEquiv K F s t
    ((monomialLabelOfCardEquiv F hF).permCongr (orderedTripleLabelBlock g))

private theorem monomialOutputCoordinate_apply (i : OrderedLabel.{0} (n + m)) (j : Bool) :
    b (ξ (i, j)) = monomialIsospectralFiberCoordinate K F (monomialLabelOfCardEquiv F hF i, j) := by
  unfold monomialOrderedOutputEvaluationCoordinates
  simp only [Equiv.symm_apply_apply, monomialLabelOfCardEquiv_cast]
  rfl

/-- The output evaluation intertwines the polynomial and output fibre automorphisms. -/
theorem monomialTriplePolynomialOutputEquiv_eval (p : P) :
    aeval b (monomialTriplePolynomialEquiv K s t g p) =
      monomialTriplePolynomialOutputEquiv K s t g F hF (aeval b p) := by
  suffices he : (aeval b).comp (monomialTriplePolynomialEquiv K s t g).toAlgHom =
      (monomialTriplePolynomialOutputEquiv K s t g F hF).toAlgHom.comp (aeval b) from
    DFunLike.congr_fun he p
  apply MvPolynomial.algHom_ext
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := (ξ).surjective k
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, monomialTriplePolynomialEquiv_X, map_mul,
    aeval_X, aeval_C, ← Algebra.smul_def, monomialTripleEquationPerm_coordinate, monomialOutputCoordinate_apply,
    monomialTriplePolynomialOutputEquiv, monomialFibrePolynomialEquiv_coordinate, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]
  unfold monomialTriplePolynomialAxisWeight
  rw [Equiv.symm_apply_apply]
  cases j <;> rfl

end Output

section Triple

variable (D E F : YoungDiagram) (hD : D.card = n) (hE : E.card = m) (hF : F.card = n + m)
local notation "F₁" => monomialIsospectralFiberRing K D
local notation "F₂" => monomialIsospectralFiberRing K E
local notation "F₃" => monomialIsospectralFiberRing K F

/-- The tensor of the two evaluation operators is the native monomial
triple coefficient operator, with relabelling followed by scaling. -/
theorem monomialTriplePolynomialCoefficients_eq_relabel_scale :
    (Algebra.TensorProduct.congr (monomialTriplePolynomialInputEquiv K s t g D E hD hE)
      (monomialTriplePolynomialOutputEquiv K s t g F hF)).toAlgHom =
      (monomialTripleChartFibreScale K D E F s t).comp (monomialTripleChartFibreRelabel K D E F hD hE hF g) := by
  apply Algebra.TensorProduct.ext'
  intro p z
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.congr_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.map_tmul, monomialTriplePolynomialInputEquiv, monomialTriplePolynomialOutputEquiv,
      monomialTripleChartFibreScale, monomialTripleChartFibreRelabel, AlgEquiv.trans_apply,
      monomialFibrePolynomialEquiv, monomialFibrePolynomialScaleEquiv, monomialFibrePolynomialRelabelEquiv, AlgEquiv.ofAlgHom_apply]
  | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]

end Triple

end QtSelection.Geometry.Character
