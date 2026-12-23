import QtSelection.Jack.AlphaOne
import QtSelection.Jack.StableStructureCoefficients
import QtSelection.Macdonald.ClassicalLR

/-!
# The Littlewood–Richardson value of a Jack coefficient at one

The regular basis at α = 1 reduces to the Schur basis in each degree needed
by the product. This identifies the specialization of the stable Jack
coefficient with the Littlewood–Richardson coefficient.
-/

noncomputable section

namespace QtSelection.Jack

open MvPolynomial PartitionDivision.Macdonald
open _root_.QtSelection.Macdonald (productCoeff schurBasis coe_schurBasis schurStructureCoeff
  schurStructureCoeff_eq_lrCoefficient isLexUnitriangular_schurVec_rat
  partitionVectorOfDiagram requiredVariables youngDiagram_partitionVectorOfDiagram
  card_youngDiagram_eq_partitionVectorDegree stableStructureCoeff)

variable {N : ℕ}

private theorem productCoeff_eq_schurStructureCoeff_of_stable_agreement
    (b : Module.Basis (Nat.PartitionVector N) ℚ (symmetricSubalgebra (Fin N) ℚ))
    (hb : ∀ i, partitionVectorDegree i ≤ N → (b i : MvPolynomial (Fin N) ℚ) = schurVec ℚ i)
    (lam mu nu : Nat.PartitionVector N)
    (hN : partitionVectorDegree lam + partitionVectorDegree mu ≤ N) :
    productCoeff b lam mu nu = schurStructureCoeff lam mu nu := by
  classical
  let B := schurBasis N ℚ
  let c := B.repr (B lam * B mu)
  have hdeg (i : Nat.PartitionVector N) (hi : i ∈ c.support) : partitionVectorDegree i ≤ N := by
    have hc : schurStructureCoeff lam mu i ≠ 0 := Finsupp.mem_support_iff.mp hi
    rw [schurStructureCoeff_eq_lrCoefficient] at hc
    have hSize : (youngDiagram i).card = (youngDiagram lam).card + (youngDiagram mu).card := by
      by_contra hne
      exact hc (by rw [LR.coefficient_eq_zero_of_card_ne hne, Nat.cast_zero])
    rw [card_youngDiagram_eq_partitionVectorDegree, card_youngDiagram_eq_partitionVectorDegree,
      card_youngDiagram_eq_partitionVectorDegree] at hSize
    rw [hSize]
    exact hN
  have hexp : ∑ i ∈ c.support, c i • b i = b lam * b mu := by
    apply Subtype.val_injective
    have h := congrArg Subtype.val (B.linearCombination_repr (B lam * B mu))
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum,
      SetLike.val_smul, MulMemClass.coe_mul] at h ⊢
    have hp (i : Nat.PartitionVector N) (hi : i ∈ c.support) :
        (B i : MvPolynomial (Fin N) ℚ) = b i := (coe_schurBasis ℚ i).trans (hb i (hdeg i hi)).symm
    rw [hb lam (by omega), hb mu (by omega)]
    change (∑ i ∈ c.support, c i • (b i : MvPolynomial (Fin N) ℚ)) = _
    calc
      _ = ∑ i ∈ c.support, c i • (B i : MvPolynomial (Fin N) ℚ) :=
        Finset.sum_congr rfl (fun i hi ↦ congrArg (c i • ·) (hp i hi).symm)
      _ = _ := by simpa only [B, c, coe_schurBasis] using h
  change b.repr (b lam * b mu) nu = c nu
  rw [← hexp, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  by_cases hnu : nu ∈ c.support
  · simp [hnu]
  · simp [hnu, Finsupp.notMem_support_iff.mp hnu]

private def alphaOneFamily (N : ℕ) : StableFamily N AlphaOneLocal :=
  fun i h ↦ jackPAtOne h ⟨i, rfl⟩

private theorem isLexUnitriangular_alphaOneFamily (i : Nat.PartitionVector N)
    (h : partitionVectorDegree i ≤ N) : IsLexUnitriangular (alphaOneFamily N i h) i :=
  isLexUnitriangular_jackPAtOne h ⟨i, rfl⟩

/-- The regular local lift of the Jack product coefficient at α = 1. -/
def alphaOneStructureCoeff (lam mu nu : Nat.PartitionVector N) : AlphaOneLocal :=
  productCoeff (stableBasis (alphaOneFamily N) isLexUnitriangular_alphaOneFamily) lam mu nu

theorem alphaOneToField_structureCoeff (lam mu nu : Nat.PartitionVector N) :
    alphaOneToField (alphaOneStructureCoeff lam mu nu) = jackStructureCoeff lam mu nu := by
  unfold alphaOneStructureCoeff jackStructureCoeff specializedStructureCoeff
  apply map_stableProductCoeff
  intro i h
  rw [mapStableFamily, map_macdonaldDeformedFamily_residue]
  exact map_jackPAtOne_toField h ⟨i, rfl⟩

theorem alphaOneResidue_structureCoeff (lam mu nu : Nat.PartitionVector N)
    (hN : partitionVectorDegree lam + partitionVectorDegree mu ≤ N) :
    alphaOneResidue (alphaOneStructureCoeff lam mu nu) = schurStructureCoeff lam mu nu := by
  let Q : StableFamily N ℚ := fun i _ ↦ schurVec ℚ i
  let hQ : ∀ i h, IsLexUnitriangular (Q i h) i := fun i _ ↦ isLexUnitriangular_schurVec_rat i
  have hmap (i : Nat.PartitionVector N) (h : partitionVectorDegree i ≤ N) :
      MvPolynomial.map alphaOneResidue (alphaOneFamily N i h) = Q i h :=
    map_jackPAtOne_residue h ⟨i, rfl⟩
  unfold alphaOneStructureCoeff
  rw [map_stableProductCoeff alphaOneResidue (alphaOneFamily N) isLexUnitriangular_alphaOneFamily
    Q hQ hmap]
  apply productCoeff_eq_schurStructureCoeff_of_stable_agreement _ _ lam mu nu hN
  intro i h
  rw [coe_stableBasis, completeStableFamily_apply _ _ h]

/-- The stable Jack coefficient is regular at α = 1 and takes the LR value there. -/
theorem stableJackStructureCoeff_regular_with_lrCoefficient (lam mu nu : YoungDiagram) :
    ∃ c : AlphaOneLocal, alphaOneToField c = stableJackStructureCoeff lam mu nu ∧
      alphaOneResidue c = (LR.coefficient lam mu nu : ℚ) := by
  let n := structureCoeffAlphabet lam mu nu
  have hN : requiredVariables lam mu nu ≤ n := le_max_left _ _
  have hdeg : lam.card + mu.card ≤ n := le_max_right _ _
  have hlam : lam.colLen 0 ≤ n := (le_max_left _ _).trans hN
  have hmu : mu.colLen 0 ≤ n := (le_max_of_le_right (le_max_left _ _)).trans hN
  have hnu : nu.colLen 0 ≤ n := (le_max_of_le_right (le_max_right _ _)).trans hN
  refine ⟨alphaOneStructureCoeff (partitionVectorOfDiagram n lam) (partitionVectorOfDiagram n mu)
    (partitionVectorOfDiagram n nu), ?_, ?_⟩
  · rw [alphaOneToField_structureCoeff, jackStructureCoeff_ofDiagram_eq_stable lam mu nu hN hdeg]
  · rw [alphaOneResidue_structureCoeff _ _ _ (degree_add_le_structureCoeffAlphabet lam mu nu),
      schurStructureCoeff_eq_lrCoefficient, youngDiagram_partitionVectorOfDiagram lam hlam,
      youngDiagram_partitionVectorOfDiagram mu hmu, youngDiagram_partitionVectorOfDiagram nu hnu]

/-- A positive Littlewood–Richardson coefficient forces the Jack coefficient to be nonzero. -/
theorem stableJackStructureCoeff_ne_zero_of_lrCoefficient_pos (lam mu nu : YoungDiagram)
    (h : 0 < LR.coefficient lam mu nu) : stableJackStructureCoeff lam mu nu ≠ 0 := by
  obtain ⟨c, hc, hlr⟩ := stableJackStructureCoeff_regular_with_lrCoefficient lam mu nu
  intro hz
  have hc0 : c = 0 := alphaOneToField_injective (by rw [hc, hz, map_zero])
  rw [hc0, map_zero] at hlr
  exact h.ne' (Nat.cast_eq_zero.mp hlr.symm)

/-- The remaining support implication follows from the corresponding Macdonald support implication. -/
theorem stableJackStructureCoeff_ne_zero_iff_lrCoefficient_pos_of_macdonald_support
    (lam mu nu : YoungDiagram)
    (hSupport : LR.coefficient lam mu nu = 0 → stableStructureCoeff lam mu nu = 0) :
    stableJackStructureCoeff lam mu nu ≠ 0 ↔ 0 < LR.coefficient lam mu nu := by
  constructor
  · intro h
    by_contra hnot
    exact h (stableJackStructureCoeff_eq_zero_of_macdonald_eq_zero lam mu nu
      (hSupport (Nat.eq_zero_of_not_pos hnot)))
  · exact stableJackStructureCoeff_ne_zero_of_lrCoefficient_pos lam mu nu

end QtSelection.Jack
