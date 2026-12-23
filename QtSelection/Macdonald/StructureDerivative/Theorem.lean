import QtSelection.Macdonald.StructureDerivative.GramCorrection
import QtSelection.Macdonald.StructureDerivative.SchurTriangular
import QtSelection.Macdonald.StructureDerivative.JetOrthogonality
import QtSelection.Macdonald.KernelJet.RimGram

/-!
# The first-order structure coefficient formula

The actual regular basis is orthogonal for the actual diagonal Gram jet.
Its first-order coefficients are lower in dominance. The Schur Gram entries
are the weighted rim-hook Gram matrix, so the normalized correction and
the structure coefficient formula follow.
-/

noncomputable section

namespace QtSelection.Macdonald

open FirstOrder MvPolynomial YoungDiagram KernelJet
open TrivSqZeroExt (fst snd inl inlHom)

variable {N d e : ℕ}

private theorem splitDualCoefficients_injective {σ K : Type*} [CommRing K] :
    Function.Injective (splitDualCoefficients (σ := σ) (K := K)) := by
  intro p q h
  apply MvPolynomial.ext
  intro a
  apply TrivSqZeroExt.ext
  · rw [← splitDualCoefficients_fst_coeff, h, splitDualCoefficients_fst_coeff]
  · rw [← splitDualCoefficients_snd_coeff, h, splitDualCoefficients_snd_coeff]

private theorem splitDualCoefficients_map_inl {σ K : Type*} [CommRing K]
    (p : MvPolynomial σ K) :
    splitDualCoefficients (MvPolynomial.map (inlHom K K) p) = inl p := by
  have h : splitDualCoefficients.comp (MvPolynomial.map (σ := σ) (inlHom K K)) =
      inlHom (MvPolynomial σ K) (MvPolynomial σ K) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change splitDualCoefficients (MvPolynomial.map (inlHom K K) (C c)) = inl (C c)
      rw [map_C]
      change splitDualCoefficients (C (inl c)) = inl (C c)
      apply TrivSqZeroExt.ext <;> simp
    · intro i
      simp [RingHom.comp_apply]
  exact RingHom.congr_fun h p

private def allSchurIndex (h : d ≤ N) (p : d.Partition) : SchurIndex N d :=
  ⟨p, by
    rw [Fintype.card_fin, ← colLen_zero_ofPartition]
    exact (colLen_zero_le_card _).trans ((card_ofPartition p).le.trans h)⟩

private theorem split_schurPolyBasis (h : d ≤ N) (p : d.Partition) :
    splitDualCoefficients
      (TauCeti.schurPolyBasis (Fin N) (DualNumber DiagonalField) d (allSchurIndex h p) :
        MvPolynomial (Fin N) (DualNumber DiagonalField)) = inl (schurAt N p) := by
  rw [TauCeti.coe_schurPolyBasis, TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]
  change splitDualCoefficients (TauCeti.diagramSchurPoly N (DualNumber DiagonalField)
    (ofPartition p)) = _
  rw [schurAt, ← TauCeti.map_diagramSchurPoly (inlHom DiagonalField DiagonalField)]
  exact splitDualCoefficients_map_inl _

private theorem homogeneousMacdonaldJet_eq_sum (h : d ≤ N) (p : d.Partition)
    (a : d.Partition → DiagonalField)
    (ha : (macdonaldJet (partitionIndex N p)).snd = ∑ q, a q • schurAt N q) :
    homogeneousMacdonaldJet h p =
      ∑ q : d.Partition, parts (if q = p then 1 else 0) (a q) •
        TauCeti.schurPolyBasis (Fin N) (DualNumber DiagonalField) d (allSchurIndex h q) := by
  classical
  apply Subtype.ext
  apply splitDualCoefficients_injective
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, map_sum,
    MvPolynomial.smul_eq_C_mul, map_mul, splitDualCoefficients_C,
    split_schurPolyBasis, split_homogeneousMacdonaldJet]
  apply TrivSqZeroExt.ext
  · rw [macdonaldJet_fst, schurVec_partitionIndex h]
    simp [TrivSqZeroExt.fst_sum, apply_ite, ite_mul, Finset.sum_ite_eq']
  · rw [ha]
    simp only [TrivSqZeroExt.snd_sum, DualNumber.snd_mul, parts_fst, parts_snd,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mul_zero, zero_add,
      ← MvPolynomial.smul_eq_C_mul]

private theorem gramJet_fst_all (h : d ≤ N) (p q : d.Partition) :
    (gramJet N d (allSchurIndex h p) (allSchurIndex h q)).fst =
      if p = q then 1 else 0 := by
  classical
  have heq := congrFun (congrFun (matrixFirst_gramJet N d) (allSchurIndex h p)) (allSchurIndex h q)
  have hidx : allSchurIndex h p = allSchurIndex h q ↔ p = q := by
    exact Subtype.ext_iff
  simpa only [matrixFirst, Matrix.map_apply, Matrix.one_apply, hidx] using heq

private theorem bilinForm_pair_sum_coordinates {R V ι : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Fintype ι] (B : LinearMap.BilinForm R V) (v : ι → V) (a b : ι → R) :
    B (∑ i, a i • v i) (∑ j, b j • v j) = ∑ i, ∑ j, a i * B (v i) (v j) * b j := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual Macdonald basis has the lower Schur jet throughout a stable alphabet. -/
theorem hasLowerSchurJet_of_stableRange {bound : ℕ} (h : bound ≤ N) :
    HasLowerSchurJet N bound := by
  classical
  let a (k : ℕ) (p q : k.Partition) : DiagonalField :=
    if hk : k ≤ N then Classical.choose (exists_macdonaldJet_snd_eq_sum_lower hk p) q else 0
  let G (k : ℕ) (p q : k.Partition) : DualNumber DiagonalField :=
    if hk : k ≤ N then gramJet N k (allSchurIndex hk p) (allSchurIndex hk q) else 0
  have ha {k : ℕ} (hk : k ≤ bound) (p : k.Partition) :
      (macdonaldJet (partitionIndex N p)).snd = ∑ q, a k p q • schurAt N q := by
    simp only [a, dite_eq_left (hk.trans h)]
    exact (Classical.choose_spec (exists_macdonaldJet_snd_eq_sum_lower (hk.trans h) p)).1
  apply hasLowerSchurJet_of_orthogonality N bound a G ha
  · intro k hk p q hdom
    simp only [a, dite_eq_left (hk.trans h)]
    exact (Classical.choose_spec (exists_macdonaldJet_snd_eq_sum_lower (hk.trans h) p)).2 q hdom
  · intro k hk p q
    simp only [G, dite_eq_left (hk.trans h)]
    exact gramJet_fst_all (hk.trans h) p q
  · intro k hk p q
    simp only [G, dite_eq_left (hk.trans h)]
    exact gramJet_snd (allSchurIndex (hk.trans h) p) (allSchurIndex (hk.trans h) q)
  · intro k hk p q hdom
    have hor := jetPairing_homogeneousMacdonaldJet_eq_zero_of_ne (hk.trans h)
      (TauCeti.strictlyDominates_iff.mp hdom).2
    rw [homogeneousMacdonaldJet_eq_sum (hk.trans h) p _ (ha hk p),
      homogeneousMacdonaldJet_eq_sum (hk.trans h) q _ (ha hk q),
      bilinForm_pair_sum_coordinates] at hor
    simpa only [G, dite_eq_left (hk.trans h), gramJet, schurGram] using hor

/-- In matching degrees, the stable Macdonald structure coefficient is regular along the diagonal,
and its diagonal derivative is the negative weighted sum of its first-order integers. -/
theorem stableStructureCoeff_diagonalDerivative
    (lam : d.Partition) (mu : e.Partition) (ν : (d + e).Partition) :
    ∃ f : DiagonalLocal,
      toParameterField f = stableStructureCoeff (ofPartition lam) (ofPartition mu) (ofPartition ν) ∧
      differentiate f = -weightSum (diagramPhiTable (ofPartition lam) (ofPartition mu) (ofPartition ν)) :=
  stableStructureCoeff_diagonalDerivative_of_basisJet (le_refl (d + e))
    (hasLowerSchurJet_of_stableRange (le_refl (d + e))) lam mu ν

end QtSelection.Macdonald
