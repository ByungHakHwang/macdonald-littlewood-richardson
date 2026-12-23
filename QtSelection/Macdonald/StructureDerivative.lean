import QtSelection.Macdonald.StructureDerivative.BasisJet

/-!
# The derivative of the Macdonald structure coefficient

This file transports the first-order change of basis to the actual regular
Macdonald structure coefficients. Schur multiplication and the strict
dominance-lower power-sum matrix identify the resulting coefficients with Φ.
The derivative theorem has the normalized first-order correction of each basis
vector as a hypothesis.
-/

noncomputable section

namespace QtSelection.Macdonald

open FirstOrder PartitionDivision.Macdonald YoungDiagram MvPolynomial
open TrivSqZeroExt (fst snd)

variable {N d e : ℕ}

/-- The polynomial representing `U_r s_κ` in the Schur basis. -/
def lowerSchurAt (N r : ℕ) (κ : d.Partition) : MvPolynomial (Fin N) DiagonalField :=
  ∑ θ, (lowerGram r κ θ : DiagonalField) • schurAt N θ

/-- The normalized first-order correction obtained from the Schur Gram equations. -/
def HasLowerSchurJet (N bound : ℕ) : Prop :=
  ∀ {k : ℕ}, k ≤ bound → ∀ p : k.Partition,
    (macdonaldJet (partitionIndex N p)).snd =
      -∑ r ∈ Finset.Icc 1 bound, weight r • lowerSchurAt N r p

private theorem schurAt_mul (N : ℕ) (lam : d.Partition) (mu : e.Partition) :
    schurAt N lam * schurAt N mu =
      ∑ p : (d + e).Partition, (lrCoeff lam mu p : DiagonalField) • schurAt N p := by
  have h := TauCeti.diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau
    (R := DiagonalField) (N := N) (ofPartition lam) (ofPartition mu)
  rw [card_ofPartition, card_ofPartition] at h
  simpa only [schurAt, lrCoeff, LR.coefficient, Int.cast_natCast, nsmul_eq_mul,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast] using h

private theorem lowerSchurAt_toPartition (r : ℕ) (D : YoungDiagram)
    (h : D.card = d) :
    lowerSchurAt N r (D.toPartition rfl) = lowerSchurAt N r (D.toPartition h) := by
  subst d
  rfl

private def lowerSchurFromDiagram (N r : ℕ) (D : YoungDiagram) :
    MvPolynomial (Fin N) DiagonalField :=
  lowerSchurAt N r (D.toPartition rfl)

private theorem lowerSchurFromDiagram_ofPartition (r : ℕ) (p : d.Partition) :
    lowerSchurFromDiagram N r (ofPartition p) = lowerSchurAt N r p := by
  unfold lowerSchurFromDiagram
  rw [lowerSchurAt_toPartition (d := d) r (ofPartition p) (card_ofPartition p),
    toPartition_ofPartition]

private theorem exists_lowerSchurOperator (N : ℕ) :
    ∃ U : ℕ → MvPolynomial (Fin N) DiagonalField →ₗ[DiagonalField]
        MvPolynomial (Fin N) DiagonalField,
      ∀ r {k : ℕ} (_hk : k ≤ N) (p : k.Partition),
        U r (schurAt N p) = lowerSchurAt N r p := by
  let W := symmetricSubalgebra (Fin N) DiagonalField
  let b := schurBasis N DiagonalField
  let g (r : ℕ) (v : Nat.PartitionVector N) :=
    lowerSchurFromDiagram N r (youngDiagram v)
  let F (r : ℕ) := b.constr DiagonalField (g r)
  have hex (r : ℕ) := LinearMap.exists_extend (p := W.toSubmodule) (F r)
  let U (r : ℕ) := Classical.choose (hex r)
  refine ⟨U, ?_⟩
  intro r k hk p
  have hU := congrArg
    (fun f : W.toSubmodule →ₗ[DiagonalField] MvPolynomial (Fin N) DiagonalField =>
      f (b (partitionIndex N p))) (Classical.choose_spec (hex r))
  simpa only [U, W, b, g, F, LinearMap.comp_apply, Submodule.subtype_apply,
    coe_schurBasis, schurVec_partitionIndex hk, Module.Basis.constr_basis,
    youngDiagram_partitionIndex hk, lowerSchurFromDiagram_ofPartition] using hU

private theorem exists_schurCoordinate (h : d ≤ N) (ν : d.Partition) :
    ∃ c : MvPolynomial (Fin N) DiagonalField →ₗ[DiagonalField] DiagonalField,
      ∀ p : d.Partition, c (schurAt N p) = if p = ν then 1 else 0 := by
  classical
  let W := symmetricSubalgebra (Fin N) DiagonalField
  let b := schurBasis N DiagonalField
  obtain ⟨c, hc⟩ := LinearMap.exists_extend (p := W.toSubmodule) (b.coord (partitionIndex N ν))
  refine ⟨c, ?_⟩
  intro p
  have hcp := congrArg (fun f : W.toSubmodule →ₗ[DiagonalField] DiagonalField =>
    f (b (partitionIndex N p))) hc
  have hindex : partitionIndex N p = partitionIndex N ν ↔ p = ν :=
    (partitionIndex_injective h).eq_iff
  simpa only [W, b, LinearMap.comp_apply, Submodule.subtype_apply, coe_schurBasis,
    schurVec_partitionIndex h, Module.Basis.coord_apply, Module.Basis.repr_self_apply, hindex]
    using hcp

/-- In the finite stable range, given the normalized basis jets, the diagonal derivative
of the structure coefficient is the negative weighted sum of the first-order integers. -/
theorem differentiate_structureCoeffDiagonal_of_basisJet
    (h : d + e ≤ N) (hjet : HasLowerSchurJet N (d + e))
    (lam : d.Partition) (mu : e.Partition) (ν : (d + e).Partition) :
    differentiate (structureCoeffDiagonal (partitionIndex N lam) (partitionIndex N mu)
      (partitionIndex N ν)) =
      -∑ r ∈ Finset.Icc 1 (d + e), weight r * (phi r lam mu ν : DiagonalField) := by
  classical
  have hd : d ≤ d + e := Nat.le_add_right _ _
  have he : e ≤ d + e := Nat.le_add_left _ _
  obtain ⟨U, hU⟩ := exists_lowerSchurOperator N
  obtain ⟨coord, hcoord⟩ := exists_schurCoordinate h ν
  let indices := Finset.Icc 1 (d + e)
  let T := ∑ r ∈ indices, weight r • U r
  have hP {k : ℕ} (hk : k ≤ d + e) (p : k.Partition) :
      macdonaldJet (partitionIndex N p) = deform T (schurAt N p) := by
    apply TrivSqZeroExt.ext
    · rw [macdonaldJet_fst, schurVec_partitionIndex (hk.trans h)]
      simp [deform]
    · rw [hjet hk p]
      simp only [deform, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        zero_add, T, indices, LinearMap.sum_apply, LinearMap.smul_apply, hU _ (hk.trans h)]
  have hprod := macdonaldJet_mul_sum (N := N) h lam mu
  simp_rw [hP hd lam, hP he mu, hP (le_refl (d + e))] at hprod
  have heval := structureConstant_derivative_sum Finset.univ
      (schurAt N) coord ν (Finset.mem_univ ν) (fun i _ => hcoord i)
      indices weight U (schurAt N lam) (schurAt N mu)
      (fun p => jet (structureCoeffDiagonal (partitionIndex N lam) (partitionIndex N mu)
        (partitionIndex N p))) hprod
  change differentiate _ = _ at heval
  rw [heval]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  have hcoordSum (x : (d + e).Partition → DiagonalField) :
      coord (∑ p, x p • schurAt N p) = x ν := by
    simp only [map_sum, map_smul, hcoord, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcoordMul (a : d.Partition) (b : e.Partition) :
      coord (schurAt N a * schurAt N b) = (lrCoeff a b ν : DiagonalField) := by
    rw [schurAt_mul]
    exact hcoordSum _
  have hLeft :
      coord (lowerSchurAt N r lam * schurAt N mu) =
        ∑ θ, (lowerGram r lam θ : DiagonalField) * lrCoeff θ mu ν := by
    simp only [lowerSchurAt, Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul,
      hcoordMul, smul_eq_mul]
  have hRight :
      coord (schurAt N lam * lowerSchurAt N r mu) =
        ∑ θ, (lowerGram r mu θ : DiagonalField) * lrCoeff lam θ ν := by
    simp only [lowerSchurAt, Finset.mul_sum, Algebra.mul_smul_comm, map_sum, map_smul,
      hcoordMul, smul_eq_mul]
  have hOutput :
      coord (U r (schurAt N lam * schurAt N mu)) =
        ∑ κ : (d + e).Partition, (lrCoeff lam mu κ : DiagonalField) * lowerGram r κ ν := by
    rw [schurAt_mul]
    simp only [map_sum, map_smul, hU r h, lowerSchurAt, hcoordSum, smul_eq_mul]
  simp only [leibnizDefect, map_add, map_sub, hU r (hd.trans h), hU r (he.trans h),
    hLeft, hRight, hOutput, phi, ite_eq_right (Nat.ne_of_gt (Finset.mem_Icc.mp hr).1),
    Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul]

/-- The finite derivative formula with the finitely supported table `diagramPhiTable`. -/
theorem differentiate_structureCoeffDiagonal_eq_phiTable_of_basisJet
    (h : d + e ≤ N) (hjet : HasLowerSchurJet N (d + e))
    (lam : d.Partition) (mu : e.Partition) (ν : (d + e).Partition) :
    differentiate (structureCoeffDiagonal (partitionIndex N lam) (partitionIndex N mu)
      (partitionIndex N ν)) =
      -weightSum (diagramPhiTable (ofPartition lam) (ofPartition mu) (ofPartition ν)) := by
  let φ := diagramPhiTable (ofPartition lam) (ofPartition mu) (ofPartition ν)
  have hs : φ.support ⊆ Finset.Icc 1 (d + e) := by
    intro r hr
    have hnz : phi r lam mu ν ≠ 0 := by
      simpa only [φ, diagramPhiTable_apply, diagramPhi_ofPartition] using
        Finsupp.mem_support_iff.mp hr
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun h0 => hnz (h0 ▸ phi_zero _ _ _)),
      not_lt.mp (fun hlt => hnz (phi_eq_zero_of_gt hlt _ _ _))⟩
  have hw : weightSum φ = ∑ r ∈ Finset.Icc 1 (d + e), weight r * (phi r lam mu ν : DiagonalField) := by
    rw [weightSum, Finsupp.sum_of_support_subset φ hs _ (by intro r; simp)]
    apply Finset.sum_congr rfl
    intro r _
    simp only [φ, diagramPhiTable_apply, diagramPhi_ofPartition, mul_comm]
  rw [differentiate_structureCoeffDiagonal_of_basisJet h hjet lam mu ν]
  exact congrArg Neg.neg hw.symm

/-- The finite formula applies to the regular stable coefficient in any stable alphabet. -/
theorem stableStructureCoeff_diagonalDerivative_of_basisJet
    (h : d + e ≤ N) (hjet : HasLowerSchurJet N (d + e))
    (lam : d.Partition) (mu : e.Partition) (ν : (d + e).Partition) :
    ∃ f : DiagonalLocal,
      toParameterField f = stableStructureCoeff (ofPartition lam) (ofPartition mu) (ofPartition ν) ∧
      differentiate f = -weightSum (diagramPhiTable (ofPartition lam) (ofPartition mu) (ofPartition ν)) := by
  refine ⟨structureCoeffDiagonal (partitionIndex N lam) (partitionIndex N mu)
    (partitionIndex N ν), ?_, differentiate_structureCoeffDiagonal_eq_phiTable_of_basisJet h hjet
      lam mu ν⟩
  rw [toParameterField_structureCoeffDiagonal]
  apply structureCoeff_ofDiagram_eq_stable
  unfold requiredVariables
  refine max_le ?_ (max_le ?_ ?_)
  · exact (colLen_zero_le_card _).trans ((card_ofPartition lam).le.trans ((Nat.le_add_right _ _).trans h))
  · exact (colLen_zero_le_card _).trans ((card_ofPartition mu).le.trans ((Nat.le_add_left _ _).trans h))
  · exact (colLen_zero_le_card _).trans ((card_ofPartition ν).le.trans h)

end QtSelection.Macdonald
