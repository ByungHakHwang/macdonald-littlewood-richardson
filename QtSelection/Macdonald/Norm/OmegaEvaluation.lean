import QtSelection.Macdonald.Duality.PQ
import QtSelection.Macdonald.Norm.UniversalEvaluation

/-!
# The Macdonald hook norm from principal evaluation

Plethystic evaluation of the Macdonald involution changes the evaluation
parameter to its reciprocal. The principal numerator then transposes, and
the dual-basis relation identifies the remaining scalar with the hook norm.
-/

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial PartitionDivision.Macdonald YoungDiagram

variable {N d : ℕ}

local notation "V" => TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d

/-- Plethystic evaluation on the stable homogeneous space. -/
def plethysticEvaluate (h : d ≤ N) (t u : QTField) : V →ₗ[QTField] QTField :=
  (genericPowerSumBasis N d h).constr QTField (fun r ↦ plethysticPartsValue t u r.parts)

@[simp] theorem plethysticEvaluate_basis (h : d ≤ N) (t u : QTField) (r : d.Partition) :
    plethysticEvaluate h t u (genericPowerSumBasis N d h r) =
      plethysticPartsValue t u r.parts :=
  (genericPowerSumBasis N d h).constr_basis QTField _ r

theorem plethysticEvaluate_eq_sum (h : d ≤ N) (t u : QTField) (x : V) :
    plethysticEvaluate h t u x =
      ∑ r, (genericPowerSumBasis N d h).repr x r * plethysticPartsValue t u r.parts := by
  have hEval := congrArg (plethysticEvaluate h t u) ((genericPowerSumBasis N d h).sum_repr x)
  simpa only [map_sum, map_smul, smul_eq_mul, plethysticEvaluate_basis] using hEval.symm

/-- The reciprocal substitution identity for any homogeneous vector. -/
theorem plethysticEvaluate_omega (h : d ≤ N) (u : QTField) (hu : u ≠ 0) (x : V) :
    plethysticEvaluate h qParameter u (genericOmega h x) =
      (-u) ^ d * plethysticEvaluate h tParameter u⁻¹ x := by
  let b := genericPowerSumBasis N d h
  have hMap : (plethysticEvaluate h qParameter u).comp (genericOmega h) =
      (-u) ^ d • plethysticEvaluate h tParameter u⁻¹ := by
    apply b.ext
    intro r
    have hOmega : genericOmega h (b r) = omegaPartsScale qParameter tParameter r.parts • b r := by
      dsimp only [b]
      rw [genericPowerSumBasis_apply]
      exact omegaHomogeneous_powerSumVector N d h qParameter tParameter
        one_sub_qParameter_pow_ne_zero one_sub_tParameter_pow_ne_zero
        isUnit_det_macdonaldGFamily_fractionRing r
    rw [LinearMap.comp_apply, LinearMap.smul_apply, hOmega, map_smul]
    simp only [b, plethysticEvaluate_basis, smul_eq_mul, ← r.parts_sum]
    apply omegaPartsScale_mul_plethysticPartsValue _ _ _ _ (fun _ hr ↦ r.parts_pos hr) _ _ hu
    · intro a ha
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (r.parts_pos ha).ne'
      exact one_sub_qParameter_pow_ne_zero n
    · intro a ha
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (r.parts_pos ha).ne'
      exact one_sub_tParameter_pow_ne_zero n
  exact DFunLike.congr_fun hMap x

private theorem map_swap_psumPart (r : d.Partition) :
    MvPolynomial.map swapQTParameters.toRingHom (psumPart (Fin N) QTField r) =
      psumPart (Fin N) QTField r := by
  simp only [psumPart, map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro n _
  simp only [Function.comp_apply, psum, map_sum, map_pow, map_X]

private theorem swap_plethysticPartsValue (t u : QTField) (parts : Multiset ℕ) :
    swapQTParameters (plethysticPartsValue t u parts) =
      plethysticPartsValue (swapQTParameters t) (swapQTParameters u) parts := by
  unfold plethysticPartsValue
  rw [map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro a _
  simp only [Function.comp_apply, plethysticPowerValue, map_div₀, map_sub, map_one, map_pow]

/-- Exchanging all polynomial coefficients commutes with plethystic evaluation
when both evaluation parameters are exchanged. -/
theorem plethysticEvaluate_swap (h : d ≤ N) (t u : QTField) (x y : V)
    (hy : (y : MvPolynomial (Fin N) QTField) =
      MvPolynomial.map swapQTParameters.toRingHom (x : MvPolynomial (Fin N) QTField)) :
    plethysticEvaluate h (swapQTParameters t) (swapQTParameters u) y =
      swapQTParameters (plethysticEvaluate h t u x) := by
  let b := genericPowerSumBasis N d h
  have hX : (x : MvPolynomial (Fin N) QTField) =
      ∑ r, b.repr x r • psumPart (Fin N) QTField r := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, b, genericPowerSumBasis_apply,
      powerSumVector] using congrArg Subtype.val (b.sum_repr x).symm
  have hY : y = ∑ r, swapQTParameters (b.repr x r) • b r := by
    apply Subtype.ext
    rw [hy, hX]
    simp only [Submodule.coe_sum, Submodule.coe_smul, b, genericPowerSumBasis_apply,
      powerSumVector, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, map_C, map_swap_psumPart]
    rfl
  rw [plethysticEvaluate_eq_sum h t u x, map_sum, hY]
  simp only [map_sum, map_smul, smul_eq_mul, b, plethysticEvaluate_basis, map_mul,
    swap_plethysticPartsValue]

/-- The stable basis and its version used for principal evaluation agree. -/
theorem stableMacdonaldPBasis_eq_vector (h : d ≤ N) (p : d.Partition) :
    stableMacdonaldPBasis h p = stableMacdonaldVector h p := by
  apply Subtype.ext
  rw [coe_stableMacdonaldPBasis]
  exact (coe_macdonaldPBasis N d ⟨partitionIndex N p, degree_partitionIndex h p⟩).symm

theorem plethysticEvaluate_stableMacdonaldPBasis (h : d ≤ N) (p : d.Partition) (u : QTField) :
    plethysticEvaluate h tParameter u (stableMacdonaldPBasis h p) =
      (stablePrincipalPolynomial p).eval u := by
  rw [plethysticEvaluate_eq_sum, eval_stablePrincipalPolynomial_eq_sum h,
    stableMacdonaldPBasis_eq_vector]
  rfl

theorem plethysticEvaluate_stableSwappedMacdonaldPBasis
    (h : d ≤ N) (p : d.Partition) (u : QTField) :
    plethysticEvaluate h qParameter u (stableSwappedMacdonaldPBasis h p) =
      (swappedPrincipalPolynomial p).eval u := by
  let u' := swapQTParameters u
  have hu : swapQTParameters u' = u := swapQTParameters_involutive u
  have hy : (stableSwappedMacdonaldPBasis h p : MvPolynomial (Fin N) QTField) =
      MvPolynomial.map swapQTParameters.toRingHom (stableMacdonaldPBasis h p :
        MvPolynomial (Fin N) QTField) := by
    rw [stableSwappedMacdonaldPBasis_apply, coe_swappedMacdonaldPVector, coe_stableMacdonaldPBasis]
    rfl
  have hEval := plethysticEvaluate_swap h tParameter u' _ _ hy
  rw [swapQTParameters_t, hu, plethysticEvaluate_stableMacdonaldPBasis] at hEval
  have hEvalMap := Polynomial.eval_map_apply swapQTParameters.toRingHom
    (p := stablePrincipalPolynomial p) u'
  rw [show swapQTParameters.toRingHom u' = u from hu] at hEvalMap
  exact hEval.trans hEvalMap.symm

/-- The squared norm of a monic Macdonald function is the product of its
upper hooks divided by the product of its lower hooks. -/
theorem stableMacdonaldPBasis_pairing_self_eq_hookNorm (h : d ≤ N) (p : d.Partition) :
    KernelJet.genericPairing N d (stableMacdonaldPBasis h p) (stableMacdonaldPBasis h p) =
      diagramUpperProduct (ofPartition p) / diagramLowerProduct (ofPartition p) := by
  let u := qParameter⁻¹
  let X := ∏ s ∈ (ofPartition p).transpose.cells, cellNumerator tParameter qParameter u s
  have hX : X ≠ 0 := swappedCellNumeratorProduct_at_qInv_ne_zero _
  have hS := cellNumerator_product_swap qParameter tParameter u (ofPartition p)
    (inv_ne_zero qParameter_ne_zero)
  have hd : (ofPartition p).cells.card = d := card_ofPartition p
  rw [hd] at hS
  have hEval := plethysticEvaluate_omega h u (inv_ne_zero qParameter_ne_zero)
    (stableMacdonaldPBasis h p)
  rw [genericOmega_stableMacdonaldP, map_smul, smul_eq_mul,
    plethysticEvaluate_stableSwappedMacdonaldPBasis, plethysticEvaluate_stableMacdonaldPBasis,
    eval_swappedPrincipalPolynomial_eq_cell_form, eval_stablePrincipalPolynomial_eq_cell_form,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.transpose_transpose] at hEval
  have hCancel : _ * (X / diagramUpperProduct (ofPartition p)) =
      X / diagramLowerProduct (ofPartition p) := hEval.trans (by rw [← mul_div_assoc, hS])
  apply mul_right_cancel₀ (div_ne_zero hX (diagramUpperProduct_ne_zero _))
  rw [hCancel]
  field_simp [diagramUpperProduct_ne_zero, diagramLowerProduct_ne_zero]

end QtSelection.Macdonald
