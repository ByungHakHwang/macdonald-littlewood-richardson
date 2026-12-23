module

public import QtSelection.Hook
public import QtSelection.Macdonald.Pairing
public import PartitionDivision.Macdonald.BasicLexUnitriangular

/-!
# The one-row Macdonald norm

The one-row generating polynomial is dual to its monic Macdonald vector.
Its leading coefficient is the product of the one-row hook ratios.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial PartitionDivision.Macdonald

/-- The one-row partition vector, including the empty row when `n = 0`. -/
def oneRowVector (N n : ℕ) : Nat.PartitionVector (N + 1) :=
  ⟨fun i ↦ if i = 0 then n else 0, by
    intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := le_antisymm (hj ▸ hij) (Fin.zero_le _)
      simp [hi, hj]
    · simp [hj]⟩

@[simp] theorem oneRowVector_apply (N n : ℕ) (i : Fin (N + 1)) :
    oneRowVector N n i = if i = 0 then n else 0 := rfl

@[simp] theorem partitionVectorDegree_oneRowVector (N n : ℕ) :
    partitionVectorDegree (oneRowVector N n) = n := by
  simp [partitionVectorDegree, Finset.sum_ite_eq']

@[simp] theorem partitionVectorFinsupp_oneRowVector (N n : ℕ) :
    partitionVectorFinsupp (oneRowVector N n) = Finsupp.single 0 n := by
  ext i
  simp [Finsupp.single_apply, eq_comm]

private theorem oneRowVector_eq_of_apply_zero_eq (N n : ℕ)
    (mu : Nat.PartitionVector (N + 1)) (hdegree : partitionVectorDegree mu = n)
    (hzero : mu 0 = n) : mu = oneRowVector N n := by
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin (N + 1))) mu (Finset.mem_univ 0)
  rw [hzero, ← partitionVectorDegree, hdegree] at hsum
  have hrest : ∑ i ∈ (Finset.univ : Finset (Fin (N + 1))).erase 0, mu i = 0 := by omega
  ext i
  by_cases hi : i = 0
  · simp [hi, hzero]
  · have hmem : i ∈ (Finset.univ : Finset (Fin (N + 1))).erase 0 := by simp [hi]
    have hle := Finset.single_le_sum (f := fun j ↦ mu j) (fun _ _ ↦ Nat.zero_le _) hmem
    rw [hrest] at hle
    simp [hi, Nat.eq_zero_of_le_zero hle]

theorem lexKey_lt_oneRowVector (N n : ℕ) (mu : Nat.PartitionVector (N + 1))
    (hdegree : partitionVectorDegree mu = n) (hne : mu ≠ oneRowVector N n) :
    lexKey mu < lexKey (oneRowVector N n) := by
  have hle : mu 0 ≤ n := by
    rw [← hdegree, partitionVectorDegree]
    exact Finset.single_le_sum (f := fun i ↦ mu i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
  rw [lexKey_lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨(0 : Fin (N + 1)), fun j hj ↦ (not_lt_of_ge (Fin.zero_le j) hj).elim, ?_⟩
  have hlt : mu 0 < n := lt_of_le_of_ne hle fun heq ↦ hne (oneRowVector_eq_of_apply_zero_eq N n mu hdegree heq)
  simpa [Finsupp.single_apply] using hlt

theorem coeff_macdonaldP_single_zero (N n : ℕ)
    (mu : Nat.PartitionVector (N + 1)) (hdegree : partitionVectorDegree mu = n) :
    (macdonaldP mu).coeff (Finsupp.single 0 n) = if mu = oneRowVector N n then 1 else 0 := by
  by_cases heq : mu = oneRowVector N n
  · subst mu
    simpa using (isLexUnitriangular_macdonaldP (oneRowVector N n)).coeff_self
  · have hlt := lexKey_lt_oneRowVector N n mu hdegree heq
    simpa [heq] using
      (isLexUnitriangular_macdonaldP mu).coeff_eq_zero_of_lt (oneRowVector N n) hlt

/-- The one-row generating coefficient is the product of the ratios
over all arms of a row of length `n`. -/
theorem macdonaldGCoeff_eq_oneRowHookProduct (n : ℕ) :
    macdonaldGCoeff macdonaldParamQ macdonaldParamT n =
      ∏ a ∈ Finset.range n, hookRatio (a, 0) := by
  rw [macdonaldGCoeff_eq_prod_div]
  apply Finset.prod_congr rfl
  intro a _
  simp [hookRatio, hookLower_eq, hookUpper_eq, qParameter, tParameter, qPolynomial, tPolynomial,
    mul_comm]

/-- The one-row index for the finite generating and monomial bases. -/
def oneRowPartIndex (N n : ℕ) :
    {mu : Nat.Partition n // mu.parts.card ≤ Fintype.card (Fin (N + 1))} :=
  ⟨Nat.Partition.indiscrete n, by
    cases n with
    | zero => simp
    | succ n => simp [Nat.Partition.indiscrete_parts]⟩

private def firstWeightIndex (N : ℕ) : Fin (N + 1) :=
  (Fintype.equivFin (Fin (N + 1))).symm ⟨0, by simp⟩

theorem rowLen_indiscrete (n i : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen i =
      if i = 0 then n else 0 := by
  rw [YoungDiagram.rowLen_ofPartition]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [Nat.Partition.indiscrete_parts hn]
    cases i <;> simp

private theorem partWeight_oneRowPartIndex (N n : ℕ) :
    TauCeti.partWeight (Fin (N + 1)) (oneRowPartIndex N n).1 =
      Finsupp.single (firstWeightIndex N) n := by
  ext i
  rw [TauCeti.partWeight_apply, oneRowPartIndex, rowLen_indiscrete, Finsupp.single_apply]
  have heq : (Fintype.equivFin (Fin (N + 1)) i).val = 0 ↔ firstWeightIndex N = i := by
    rw [firstWeightIndex, Equiv.symm_apply_eq]
    exact ⟨fun h ↦ (Fin.ext h).symm, fun h ↦ congrArg Fin.val h.symm⟩
  by_cases hi : firstWeightIndex N = i
  · simp [(heq.mpr hi), hi]
  · have hnot := mt heq.mp hi
    simp [hnot, hi]

private theorem coeff_single_eq_coeff_single_zero_of_symmetric {N : ℕ}
    (p : MvPolynomial (Fin (N + 1)) QTField) (hp : p.IsSymmetric)
    (i : Fin (N + 1)) (n : ℕ) :
    p.coeff (Finsupp.single i n) = p.coeff (Finsupp.single 0 n) := by
  let e := Equiv.swap (0 : Fin (N + 1)) i
  have h := coeff_rename_mapDomain e e.injective p (Finsupp.single 0 n)
  simpa [hp e, e, Finsupp.mapDomain_single] using h

/-- The index of the row vector in the homogeneous Macdonald basis. -/
def oneRowBasisIndex (N n : ℕ) :
    {mu : Nat.PartitionVector (N + 1) // partitionVectorDegree mu = n} :=
  ⟨oneRowVector N n, partitionVectorDegree_oneRowVector N n⟩

/-- The homogeneous vector corresponding to the generating function `gₙ`. -/
def oneRowG (N n : ℕ) :
    MvPolynomial.symmetricHomogeneousSubmodule QTField (Fin (N + 1)) n :=
  (finiteHomogeneousEquiv (N + 1) n).symm
    (macdonaldGFamily (Fin (N + 1)) macdonaldParamQ macdonaldParamT n (oneRowPartIndex N n))

@[simp] theorem coe_oneRowG (N n : ℕ) :
    (oneRowG N n : MvPolynomial (Fin (N + 1)) QTField) =
      macdonaldG (Fin (N + 1)) macdonaldParamQ macdonaldParamT n := by
  change macdonaldGPart (Fin (N + 1)) macdonaldParamQ macdonaldParamT
    (Nat.Partition.indiscrete n) = _
  cases n with
  | zero => simp [macdonaldGPart]
  | succ n => simp [macdonaldGPart, Nat.Partition.indiscrete_parts]

set_option maxHeartbeats 1000000 in
theorem finitePairing_oneRowG_macdonaldPBasis (N n : ℕ)
    (mu : {mu : Nat.PartitionVector (N + 1) // partitionVectorDegree mu = n}) :
    finitePairing (N + 1) n (oneRowG N n) (macdonaldPBasis (N + 1) n mu) =
      if mu = oneRowBasisIndex N n then 1 else 0 := by
  rw [finitePairing_apply, oneRowG, LinearEquiv.apply_symm_apply, macdonaldPairing_apply,
    ← coe_macdonaldGBasisOfIsUnit isUnit_det_macdonaldGFamily_fractionRing, Module.Basis.repr_self]
  simp only [Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [TauCeti.msymmBasis_repr_apply, partWeight_oneRowPartIndex]
  change ((macdonaldPBasis (N + 1) n mu : MvPolynomial (Fin (N + 1)) QTField).coeff
    (Finsupp.single (firstWeightIndex N) n)) = _
  rw [coe_macdonaldPBasis, coeff_single_eq_coeff_single_zero_of_symmetric _
    (macdonaldP_isSymmetric _), coeff_macdonaldP_single_zero _ _ _ mu.2]
  simp only [Subtype.ext_iff, oneRowBasisIndex]

/-- The generating polynomial (g_n) is the one-row Macdonald vector
rescaled by its hook product. -/
theorem macdonaldG_eq_oneRowHookProduct_smul_macdonaldP (N n : ℕ) :
    macdonaldG (Fin (N + 1)) macdonaldParamQ macdonaldParamT n =
      (∏ a ∈ Finset.range n, hookRatio (a, 0)) • macdonaldP (oneRowVector N n) := by
  let p := macdonaldPBasis (N + 1) n
  let row := oneRowBasisIndex N n
  let norm := finitePairing (N + 1) n (p row) (p row)
  have hnorm : norm ≠ 0 := finitePairing_macdonaldPBasis_self_ne_zero (N + 1) n row
  have hr : oneRowG N n = norm⁻¹ • p row := by
    apply p.repr.injective
    ext mu
    have he := finitePairing_oneRowG_macdonaldPBasis N n mu
    rw [finitePairing_eq_coordinate_mul_norm] at he
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    by_cases hm : row = mu
    · subst mu
      simp only [row, ite_true, mul_one] at he ⊢
      rw [← one_div]
      exact (eq_div_iff_mul_eq hnorm).2 he
    · have hsym : mu ≠ oneRowBasisIndex N n := Ne.symm hm
      simp only [hsym, ite_false] at he
      simp only [hm, ite_false, mul_zero]
      exact (mul_eq_zero.mp he).resolve_right
        (finitePairing_macdonaldPBasis_self_ne_zero (N + 1) n mu)
  have hpoly : macdonaldG (Fin (N + 1)) macdonaldParamQ macdonaldParamT n =
      norm⁻¹ • macdonaldP (oneRowVector N n) := by
    simpa only [coe_oneRowG, Submodule.coe_smul, p, row, coe_macdonaldPBasis, oneRowBasisIndex]
      using congrArg (fun x : MvPolynomial.symmetricHomogeneousSubmodule QTField
        (Fin (N + 1)) n ↦ (x : MvPolynomial (Fin (N + 1)) QTField)) hr
  have hcoeff := congrArg (fun x : MvPolynomial (Fin (N + 1)) QTField ↦
    x.coeff (Finsupp.single 0 n)) hpoly
  have hd : (Finsupp.single (0 : Fin (N + 1)) n).degree = n := by
    simp [Finsupp.degree_eq_sum]
  simp only [coeff_macdonaldG, hd, ite_true, coeff_smul, smul_eq_mul,
    coeff_macdonaldP_single_zero _ _ _ (partitionVectorDegree_oneRowVector N n), mul_one] at hcoeff
  have hlead : macdonaldGCoeff macdonaldParamQ macdonaldParamT n = norm⁻¹ := by
    have hprod :
        (∏ i : Fin (N + 1), macdonaldGCoeff macdonaldParamQ macdonaldParamT
          (Finsupp.single 0 n i)) = macdonaldGCoeff macdonaldParamQ macdonaldParamT n := by
      rw [Finset.prod_eq_single 0]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    simpa only [hprod, ite_eq_left rfl, mul_one] using hcoeff
  rw [← macdonaldGCoeff_eq_oneRowHookProduct, hlead, hpoly]

end QtSelection.Macdonald
