module

public import QtSelection.Hook
public import QtSelection.Diagram
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Swapping the Macdonald parameters

The swap of the two polynomial variables induces an involution on their
fraction field. This realizes the parameter exchange in Macdonald duality.
-/

public section

namespace QtSelection.Macdonald

/-- Exchange the two parameter variables in the polynomial coefficient ring. -/
noncomputable def swapPolynomial : QTPolynomial ≃ₐ[ℚ] QTPolynomial :=
  MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

theorem swapPolynomial_X (i : Fin 2) :
    swapPolynomial (MvPolynomial.X i) = MvPolynomial.X ((Equiv.swap (0 : Fin 2) 1) i) := by
  change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X i) = _
  rw [MvPolynomial.rename_X]

private theorem swapPolynomial_involutive : Function.Involutive swapPolynomial := by
  have h : swapPolynomial.toAlgHom.comp swapPolynomial.toAlgHom = AlgHom.id ℚ QTPolynomial := by
    apply MvPolynomial.algHom_ext
    intro i
    change swapPolynomial (swapPolynomial (MvPolynomial.X i)) = MvPolynomial.X i
    rw [swapPolynomial_X, swapPolynomial_X, Equiv.swap_apply_self]
  intro p
  exact congrArg (fun f : QTPolynomial →ₐ[ℚ] QTPolynomial ↦ f p) h

private noncomputable def swapPolynomialToField : QTPolynomial →+* QTField :=
  (algebraMap QTPolynomial QTField).comp swapPolynomial.toRingHom

private theorem swapPolynomialToField_injective : Function.Injective swapPolynomialToField :=
  (IsFractionRing.injective QTPolynomial QTField).comp swapPolynomial.injective

private noncomputable def swapField : QTField →+* QTField :=
  IsFractionRing.lift swapPolynomialToField_injective

private theorem swapField_algebraMap (p : QTPolynomial) :
    swapField (algebraMap QTPolynomial QTField p) =
      algebraMap QTPolynomial QTField (swapPolynomial p) :=
  IsFractionRing.lift_algebraMap swapPolynomialToField_injective p

private theorem swapField_involutive : Function.Involutive swapField := by
  have h : swapField.comp swapField = RingHom.id QTField := by
    apply IsFractionRing.ringHom_ext (A := QTPolynomial)
    intro p
    change swapField (swapField (algebraMap QTPolynomial QTField p)) = _
    rw [swapField_algebraMap, swapField_algebraMap, swapPolynomial_involutive]
    rfl
  intro v
  exact RingHom.congr_fun h v

/-- The parameter-exchange automorphism of `ℚ(q,t)`. -/
noncomputable def swapQTParameters : QTField ≃+* QTField :=
  RingEquiv.ofBijective swapField swapField_involutive.bijective

theorem swapQTParameters_algebraMap (p : QTPolynomial) :
    swapQTParameters (algebraMap QTPolynomial QTField p) =
      algebraMap QTPolynomial QTField (swapPolynomial p) :=
  swapField_algebraMap p

@[simp] theorem swapQTParameters_q : swapQTParameters qParameter = tParameter := by
  change swapField (algebraMap QTPolynomial QTField (MvPolynomial.X 0)) = _
  rw [swapField_algebraMap, swapPolynomial_X, Equiv.swap_apply_left]
  rfl

@[simp] theorem swapQTParameters_t : swapQTParameters tParameter = qParameter := by
  change swapField (algebraMap QTPolynomial QTField (MvPolynomial.X 1)) = _
  rw [swapField_algebraMap, swapPolynomial_X, Equiv.swap_apply_right]
  rfl

theorem swapQTParameters_involutive : Function.Involutive swapQTParameters :=
  swapField_involutive

@[simp] theorem swapQTParameters_hookLower (h : Hook) :
    swapQTParameters (hookLower h) = hookUpper h.swap := by
  simp [hookLower_eq, hookUpper_eq, mul_comm]

@[simp] theorem swapQTParameters_hookUpper (h : Hook) :
    swapQTParameters (hookUpper h) = hookLower h.swap := by
  simp [hookLower_eq, hookUpper_eq, mul_comm]

@[simp] theorem swapQTParameters_hookRatio (h : Hook) :
    swapQTParameters (hookRatio h) = (hookRatio h.swap)⁻¹ := by
  simp [hookRatio, inv_div]

/-- Product of the lower hook factors over a diagram. -/
@[expose] noncomputable def diagramLowerProduct (mu : YoungDiagram) : QTField :=
  ∏ s ∈ mu.cells, hookLower (hook mu s)

/-- Product of the upper hook factors over a diagram. -/
@[expose] noncomputable def diagramUpperProduct (mu : YoungDiagram) : QTField :=
  ∏ s ∈ mu.cells, hookUpper (hook mu s)

theorem diagramLowerProduct_ne_zero (mu : YoungDiagram) : diagramLowerProduct mu ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ ↦ hookLower_ne_zero _

theorem diagramUpperProduct_ne_zero (mu : YoungDiagram) : diagramUpperProduct mu ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ ↦ hookUpper_ne_zero _

theorem swapQTParameters_diagramLowerProduct (mu : YoungDiagram) :
    swapQTParameters (diagramLowerProduct mu) = diagramUpperProduct mu.transpose := by
  rw [diagramLowerProduct, map_prod, diagramUpperProduct]
  apply Finset.prod_bij (fun s _ ↦ s.swap)
  · intro s hs
    exact YoungDiagram.mem_transpose.2 (by simpa using hs)
  · intro s _ v _ hv
    exact Prod.swap_injective hv
  · intro s hs
    exact ⟨s.swap, YoungDiagram.mem_transpose.1 hs, Prod.swap_swap s⟩
  · intro s _
    simp [hook]

end QtSelection.Macdonald
