import QtSelection.Jack.HookNorm
import QtSelection.Jack.StableStructureCoefficients
import QtSelection.Macdonald.PowerSumPairing.Multiplicative

/-!
# The structure pairing of the integral Jack polynomials
-/

noncomputable section

namespace QtSelection.Jack

open MvPolynomial YoungDiagram _root_.QtSelection.Macdonald

variable {N d e : ℕ}

/-- Jack symmetric homogeneous polynomials in a fixed finite alphabet. -/
abbrev JackHom (N d : ℕ) := TauCeti.symmetricHomogeneousSubmodule (Fin N) JackField d

/-- The monic Jack polynomial indexed by an ordinary partition in the stable range. -/
def stableJackP (h : d ≤ N) (p : d.Partition) : JackHom N d :=
  (parameterFreePowerBasis N d h JackField).equivFun.symm (jackCoordinates h (stablePartitionVectorEquiv h p))

@[simp] theorem coe_stableJackP (h : d ≤ N) (p : d.Partition) :
    (stableJackP h p : MvPolynomial (Fin N) JackField) = jackP h (stablePartitionVectorEquiv h p) := by
  unfold jackP
  have he := realizePower_equivFun h (stableJackP h p)
  simpa only [stableJackP, LinearEquiv.apply_symm_apply] using he.symm

/-- The integral Jack polynomial, in the lower-hook normalization. -/
def integralJackP (h : d ≤ N) (p : d.Partition) : JackHom N d :=
  jackDiagramLowerProduct (ofPartition p) • stableJackP h p

/-- The Jack scalar product on the homogeneous polynomials of the chosen degree. -/
def jackHomPairing (h : d ≤ N) : LinearMap.BilinForm JackField (JackHom N d) :=
  let c := (parameterFreePowerBasis N d h JackField).equivFun.toLinearMap
  (jackPairing alpha d).compl₁₂ c c

private theorem jackHomPairing_stableJackP (h : d ≤ N) (p q : d.Partition) :
    jackHomPairing h (stableJackP h p) (stableJackP h q) =
      jackPairing alpha d (jackCoordinates h (stablePartitionVectorEquiv h p))
        (jackCoordinates h (stablePartitionVectorEquiv h q)) := by
  let c := (parameterFreePowerBasis N d h JackField).equivFun
  change jackPairing alpha d (c (c.symm _)) (c (c.symm _)) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Orthogonality of distinct monic Jack polynomials. -/
theorem jackHomPairing_stableJackP_eq_zero_of_ne (h : d ≤ N) (p q : d.Partition) (hpq : p ≠ q) :
    jackHomPairing h (stableJackP h p) (stableJackP h q) = 0 := by
  rw [jackHomPairing_stableJackP]
  exact jackCoordinates_orthogonal h _ _ ((stablePartitionVectorEquiv h).injective.ne hpq)

/-- The norm for the actual monic Jack polynomial in the finite alphabet. -/
theorem jackHomPairing_stableJackP_self (h : d ≤ N) (p : d.Partition) :
    jackHomPairing h (stableJackP h p) (stableJackP h p) =
      jackDiagramUpperProduct (ofPartition p) / jackDiagramLowerProduct (ofPartition p) := by
  rw [jackHomPairing_stableJackP]
  exact jackCoordinates_pairing_self_eq_hookNorm h p

private def jackFullBasis (N : ℕ) : Module.Basis (Nat.PartitionVector N) JackField
    (symmetricSubalgebra (Fin N) JackField) :=
  stableBasis (mapStableFamily residue (macdonaldDeformedFamily N))
    (fun la h ↦ (isLexUnitriangular_macdonaldDeformedFamily la h).map residue)

private def toJackSymmetric (N d : ℕ) : JackHom N d →ₗ[JackField]
    symmetricSubalgebra (Fin N) JackField where
  toFun f := ⟨f.1, (TauCeti.mem_symmetricHomogeneousSubmodule.mp f.2).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem toJackSymmetric_stableJackP (h : d ≤ N) (p : d.Partition) :
    toJackSymmetric N d (stableJackP h p) = jackFullBasis N (partitionIndex N p) := by
  apply Subtype.ext
  change (stableJackP h p : MvPolynomial (Fin N) JackField) = _
  rw [coe_stableJackP]
  symm
  refine (coe_stableBasis _ _ _).trans ((completeStableFamily_apply _ _
    ((degree_partitionIndex h p).trans_le h)).trans ?_)
  have hSpecialize {v : Nat.PartitionVector N} {n : ℕ}
      (hn : partitionVectorDegree v = n) (hv : n ≤ N) :
      mapStableFamily residue (macdonaldDeformedFamily N) v (hn.trans_le hv) = jackP hv ⟨v, hn⟩ := by
    subst n
    exact map_macdonaldDeformedFamily_residue v hv
  exact hSpecialize (degree_partitionIndex h p) h

private theorem stableJackP_linearIndependent (h : d ≤ N) :
    LinearIndependent JackField (stableJackP h) := by
  apply LinearIndependent.of_comp (toJackSymmetric N d)
  rw [show toJackSymmetric N d ∘ stableJackP h = jackFullBasis N ∘ partitionIndex N from
    funext (toJackSymmetric_stableJackP h)]
  exact (jackFullBasis N).linearIndependent.comp _ (partitionIndex_injective h)

private def stableJackPBasis (h : d ≤ N) : Module.Basis d.Partition JackField (JackHom N d) := by
  classical
  let b := parameterFreePowerBasis N d h JackField
  letI := Module.Finite.of_basis b
  exact basisOfLinearIndependentOfCardEqFinrank' _ (stableJackP_linearIndependent h)
    (Module.finrank_eq_card_basis b).symm

private theorem stableJackPBasis_apply (h : d ≤ N) (p : d.Partition) :
    stableJackPBasis h p = stableJackP h p := by
  classical
  let b := parameterFreePowerBasis N d h JackField
  let := Module.Finite.of_basis b
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (stableJackP h)
    (stableJackP_linearIndependent h) (Module.finrank_eq_card_basis b).symm) p

/-- Pairing any homogeneous polynomial with a monic Jack vector returns its
coordinate in the Jack basis multiplied by the output hook norm. -/
private theorem jackHomPairing_stableJackP_eq_coeff_mul_norm (h : d ≤ N) (x : JackHom N d)
    (p : d.Partition) :
    jackHomPairing h x (stableJackP h p) =
      (jackFullBasis N).repr (toJackSymmetric N d x) (partitionIndex N p) *
        (jackDiagramUpperProduct (ofPartition p) / jackDiagramLowerProduct (ofPartition p)) := by
  classical
  let n := jackDiagramUpperProduct (ofPartition p) / jackDiagramLowerProduct (ofPartition p)
  let coeff := (Finsupp.lapply (partitionIndex N p)).comp
    ((jackFullBasis N).repr.toLinearMap.comp (toJackSymmetric N d))
  have he : (jackHomPairing h).flip (stableJackP h p) = n • coeff := by
    apply (stableJackPBasis h).ext
    intro q
    rw [stableJackPBasis_apply]
    change jackHomPairing h (stableJackP h q) (stableJackP h p) =
      n * (jackFullBasis N).repr (toJackSymmetric N d (stableJackP h q)) (partitionIndex N p)
    rw [toJackSymmetric_stableJackP, Module.Basis.repr_self_apply]
    by_cases hqp : q = p
    · subst q
      rw [ite_eq_left rfl, mul_one, jackHomPairing_stableJackP_self]
    · have hne := (partitionIndex_injective h).ne hqp
      rw [ite_eq_right hne, mul_zero, jackHomPairing_stableJackP_eq_zero_of_ne h _ _ hqp]
  have hx := congrArg (fun f ↦ f x) he
  change jackHomPairing h x (stableJackP h p) = n *
    (jackFullBasis N).repr (toJackSymmetric N d x) (partitionIndex N p) at hx
  exact hx.trans (mul_comm _ _)

private theorem jackStructureCoeff_partitionIndex_eq_stable (h : d + e ≤ N)
    (p : d.Partition) (q : e.Partition) (r : (d + e).Partition) :
    jackStructureCoeff (partitionIndex N p) (partitionIndex N q) (partitionIndex N r) =
      stableJackStructureCoeff (ofPartition p) (ofPartition q) (ofPartition r) := by
  apply jackStructureCoeff_ofDiagram_eq_stable
  · simp only [requiredVariables, max_le_iff]
    exact ⟨(colLen_zero_le_card _).trans ((card_ofPartition p).le.trans (by omega)),
      (colLen_zero_le_card _).trans ((card_ofPartition q).le.trans (by omega)),
      (colLen_zero_le_card _).trans ((card_ofPartition r).le.trans h)⟩
  · simpa only [card_ofPartition] using h

/-- The monic structure coefficient times the output hook norm is the Jack
pairing of the input product with the monic output. -/
theorem jackHomPairing_multiply_stableJackP (h : d + e ≤ N)
    (p : d.Partition) (q : e.Partition) (r : (d + e).Partition) :
    jackHomPairing h (multiplyHomogeneous N d e (stableJackP (by omega) p)
        (stableJackP (by omega) q)) (stableJackP h r) =
      stableJackStructureCoeff (ofPartition p) (ofPartition q) (ofPartition r) *
        (jackDiagramUpperProduct (ofPartition r) / jackDiagramLowerProduct (ofPartition r)) := by
  rw [jackHomPairing_stableJackP_eq_coeff_mul_norm, ← jackStructureCoeff_partitionIndex_eq_stable h]
  congr 1
  have he : toJackSymmetric N (d + e) (multiplyHomogeneous N d e (stableJackP (by omega) p)
      (stableJackP (by omega) q)) = jackFullBasis N (partitionIndex N p) *
        jackFullBasis N (partitionIndex N q) := by
    rw [← toJackSymmetric_stableJackP (by omega : d ≤ N), ← toJackSymmetric_stableJackP (by omega : e ≤ N)]
    rfl
  rw [he]
  rfl

/-- The integral Jack structure pairing has one lower factor product for each
input and an upper factor product for the output. -/
theorem jackHomPairing_multiply_integralJackP (h : d + e ≤ N)
    (p : d.Partition) (q : e.Partition) (r : (d + e).Partition) :
    jackHomPairing h (multiplyHomogeneous N d e (integralJackP (by omega) p)
        (integralJackP (by omega) q)) (integralJackP h r) =
      jackDiagramLowerProduct (ofPartition p) * jackDiagramLowerProduct (ofPartition q) *
        jackDiagramUpperProduct (ofPartition r) *
          stableJackStructureCoeff (ofPartition p) (ofPartition q) (ofPartition r) := by
  simp only [integralJackP, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [jackHomPairing_multiply_stableJackP h]
  field_simp [jackDiagramLowerProduct_ne_zero]

end QtSelection.Jack
