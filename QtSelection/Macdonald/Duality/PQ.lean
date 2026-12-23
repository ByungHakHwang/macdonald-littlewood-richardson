import QtSelection.Macdonald.Duality.ElementaryBasis
import QtSelection.Macdonald.Duality.Generating
import QtSelection.Macdonald.Duality.OrthogonalTransport
import QtSelection.Macdonald.Duality.StableBasis
import QtSelection.Macdonald.Duality.SwappedBasis

/-!
# Macdonald duality in the stable range

The Macdonald isometry sends the norm-dual vector `Q_λ(q,t)` to the
monic vector `P_{λ′}(t,q)`. It follows from unitriangularity in the
generating and elementary families and orthogonal uniqueness.
-/

noncomputable section

open scoped TauCeti.DominanceOrder

namespace QtSelection.Macdonald

open MvPolynomial PartitionDivision.Macdonald

variable {N d : ℕ}

private abbrev V (N d : ℕ) := TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d

/-- The Macdonald map at the generic parameters on a stable homogeneous degree. -/
def genericOmega (h : d ≤ N) : V N d →ₗ[QTField] V N d :=
  omegaHomogeneous N d h qParameter tParameter
    one_sub_qParameter_pow_ne_zero one_sub_tParameter_pow_ne_zero
    isUnit_det_macdonaldGFamily_fractionRing

/-- The stable Macdonald `Q` vector is dual to the monic `P` family. -/
def stableMacdonaldQ (h : d ≤ N) (p : d.Partition) : V N d :=
  normalizedDual (KernelJet.genericPairing N d) (stableMacdonaldPBasis h) p

/-- Reindex the exchanged-parameter basis by ordinary partitions in the stable range. -/
def stableSwappedMacdonaldPBasis (h : d ≤ N) : Module.Basis d.Partition QTField (V N d) :=
  (swappedMacdonaldPBasis N d).reindex (stablePartitionVectorEquiv h).symm

@[simp] theorem stableSwappedMacdonaldPBasis_apply (h : d ≤ N) (p : d.Partition) :
    stableSwappedMacdonaldPBasis h p =
      swappedMacdonaldPVector N d (stablePartitionVectorEquiv h p) := by
  rw [stableSwappedMacdonaldPBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    swappedMacdonaldPBasis_apply]

private def conjugateEquiv (d : ℕ) : d.Partition ≃ d.Partition where
  toFun := Nat.Partition.conjugate
  invFun := Nat.Partition.conjugate
  left_inv := Nat.Partition.conjugate_conjugate
  right_inv := Nat.Partition.conjugate_conjugate

private theorem conjugate_antitone (p q : d.Partition) (h : p < q) :
    q.conjugate < p.conjugate := by
  exact (strictlyDominates_conjugate_iff p q).2 h

/-- The generic Macdonald map is an isometry to the exchanged pairing. -/
theorem genericOmega_preserves_pairing (h : d ≤ N) (x y : V N d) :
    swappedPairing N d (genericOmega h x) (genericOmega h y) = KernelJet.genericPairing N d x y :=
  omegaHomogeneous_preserves_pairing N d h qParameter tParameter
    one_sub_qParameter_pow_ne_zero one_sub_tParameter_pow_ne_zero
    isUnit_det_macdonaldGFamily_fractionRing (isUnit_det_macdonaldGFamily_swapped N d) x y

private def stableGeneratingBasis (h : d ≤ N) : Module.Basis d.Partition QTField (V N d) :=
  (macdonaldGBasisOfIsUnit (σ := Fin N) (n := d)
    isUnit_det_macdonaldGFamily_fractionRing).reindex (unrestrictedPartitions N d h)

private theorem genericOmega_stableGeneratingBasis (h : d ≤ N) (p : d.Partition) :
    (genericOmega h (stableGeneratingBasis h p) : MvPolynomial (Fin N) QTField) =
      esymmPart (Fin N) QTField p := by
  rw [stableGeneratingBasis, Module.Basis.reindex_apply, coe_macdonaldGBasisOfIsUnit]
  exact omegaHomogeneous_macdonaldGFamily_eq_esymmPart N d h qParameter tParameter
    qParameter_ne_zero one_sub_qParameter_pow_ne_zero one_sub_tParameter_pow_ne_zero
    (fun _ _ ↦ isUnit_det_macdonaldGFamily_fractionRing) _

private theorem stableGeneratingBasis_pairing (h : d ≤ N) (p q : d.Partition) :
    KernelJet.genericPairing N d (stableGeneratingBasis h p) (stableMonomialBasis QTField h q) =
      if p = q then 1 else 0 := by
  classical
  simp only [stableGeneratingBasis, stableMonomialBasis, Module.Basis.reindex_apply,
    coe_macdonaldGBasisOfIsUnit, KernelJet.genericPairing,
    macdonaldPairing_macdonaldGFamily_msymmBasis, (unrestrictedPartitions N d h).symm.injective.eq_iff]

private theorem genericOmega_stableGeneratingBasis_sub_monomial (h : d ≤ N) (p : d.Partition) :
    genericOmega h (stableGeneratingBasis h p) - stableMonomialBasis QTField h p.conjugate ∈
      Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iio p.conjugate) := by
  classical
  let X := genericOmega h (stableGeneratingBasis h p)
  let m := stableMonomialBasis QTField h
  apply m.mem_span_image.mpr
  intro q hq
  change q < p.conjugate
  by_contra hcmp
  have hcoeff : m.repr X q =
      (esymmPart (Fin N) QTField p).coeff (partitionVectorFinsupp (partitionIndex N q)) := by
    have hX := (TauCeti.mem_symmetricHomogeneousSubmodule.mp X.2).1
    change (stableMonomialBasis QTField h).repr X q = _
    rw [stableMonomialBasis, Module.Basis.repr_reindex_apply, TauCeti.msymmBasis_repr_apply,
      coeff_partWeight_fin hX]
    exact congrArg (fun f : MvPolynomial (Fin N) QTField ↦
      f.coeff (partitionVectorFinsupp (partitionIndex N q)))
      (genericOmega_stableGeneratingBasis h p)
  apply Finsupp.mem_support_iff.mp hq
  have hDiff : m.repr (X - m p.conjugate) = m.repr X - m.repr (m p.conjugate) :=
    map_sub m.repr X (m p.conjugate)
  change m.repr (X - m p.conjugate) q = 0
  rw [hDiff, Finsupp.sub_apply, hcoeff, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hEq : q = p.conjugate
  · subst q
    rw [coeff_esymmPart_conjugate h p, ite_eq_left rfl, sub_self]
  · have hNo : ¬ TauCeti.Dominates p.conjugate q := by
      intro hDom
      exact hcmp (TauCeti.strictlyDominates_iff.mpr ⟨hDom, Ne.symm hEq⟩)
    rw [coeff_esymmPart_eq_zero_of_not_dominates h p q hNo, ite_eq_right (Ne.symm hEq), sub_zero]

theorem stableSwappedMacdonaldPBasis_sub_mem_span_lower (h : d ≤ N) (p : d.Partition) :
    stableSwappedMacdonaldPBasis h p - stableMonomialBasis QTField h p ∈
      Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iio p) := by
  rw [stableSwappedMacdonaldPBasis_apply]
  apply mem_span_stableMonomialBasis_lower_of_coe_mem_span_dominance h p
  rw [Submodule.coe_sub, coe_stableMonomialBasis, degree_partitionIndex h]
  exact swappedMacdonaldPVector_sub_msymmVec_mem_span_dominance N d
    (stablePartitionVectorEquiv h p)

/-- Macdonald duality `ω_{q,t}(Q_λ(q,t)) = P_{λ′}(t,q)` in every stable degree. -/
theorem genericOmega_stableMacdonaldQ (h : d ≤ N) (p : d.Partition) :
    genericOmega h (stableMacdonaldQ h p) = stableSwappedMacdonaldPBasis h p.conjugate := by
  classical
  exact normalizedDual_map_eq_of_conjugate_triangular
    (conjugateEquiv d) conjugate_antitone (KernelJet.genericPairing N d) (swappedPairing N d)
    (genericOmega h) (genericOmega_preserves_pairing h)
    (stableMonomialBasis QTField h) (stableGeneratingBasis h)
    (stableMacdonaldPBasis h) (stableSwappedMacdonaldPBasis h)
    (stableGeneratingBasis_pairing h) (stableMacdonaldPBasis_sub_mem_span_lower h)
    (stableSwappedMacdonaldPBasis_sub_mem_span_lower h)
    (fun _ _ hne ↦ stableMacdonaldPBasis_pairing_eq_zero_of_ne h hne)
    (fun i j hne ↦ by
      rw [stableSwappedMacdonaldPBasis_apply, stableSwappedMacdonaldPBasis_apply]
      exact swappedPairing_PVector_eq_zero_of_ne N d ((stablePartitionVectorEquiv h).injective.ne hne))
    (stableMacdonaldPBasis_pairing_self_ne_zero h)
    (fun i ↦ by
      rw [stableSwappedMacdonaldPBasis_apply]
      exact swappedPairing_PVector_self_ne_zero N d _)
    (genericOmega_stableGeneratingBasis_sub_monomial h) p

/-- The image of a monic vector is the exchanged monic vector multiplied by
the original squared norm. -/
theorem genericOmega_stableMacdonaldP (h : d ≤ N) (p : d.Partition) :
    genericOmega h (stableMacdonaldPBasis h p) =
      KernelJet.genericPairing N d (stableMacdonaldPBasis h p) (stableMacdonaldPBasis h p) •
        stableSwappedMacdonaldPBasis h p.conjugate := by
  let c := KernelJet.genericPairing N d (stableMacdonaldPBasis h p) (stableMacdonaldPBasis h p)
  rw [← genericOmega_stableMacdonaldQ h p, ← map_smul]
  change genericOmega h _ = genericOmega h (c • (c⁻¹ • _))
  rw [smul_smul, mul_inv_cancel₀ (stableMacdonaldPBasis_pairing_self_ne_zero h p), one_smul]

end QtSelection.Macdonald
