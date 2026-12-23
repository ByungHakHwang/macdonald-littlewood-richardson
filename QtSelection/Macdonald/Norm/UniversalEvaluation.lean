import QtSelection.Macdonald.Duality.Evaluation
import QtSelection.Macdonald.Duality.Swap
import QtSelection.Macdonald.Norm.PrincipalEvaluation
import QtSelection.Macdonald.Pairing
import QtSelection.Macdonald.PowerSumPairing.Orthogonality
import QtSelection.Macdonald.StructureDerivative.BasisJet

/-!
# Stable plethystic principal evaluation

The expression obtained by substituting `(1 - u^r)/(1 - t^r)` for every
power sum is a polynomial in `u`. Its coefficients stabilize with the
finite Macdonald basis, so the evaluations at `u = t^N` determine it.
-/

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial PartitionDivision.Macdonald YoungDiagram

/-- The power-sum basis over the generic parameter field in the stable range. -/
def genericPowerSumBasis (N d : ℕ) (h : d ≤ N) :
    Module.Basis d.Partition QTField (TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d) :=
  powerSumBasis N d h qParameter tParameter one_sub_qParameter_pow_ne_zero
    one_sub_tParameter_pow_ne_zero isUnit_det_macdonaldGFamily_fractionRing

@[simp] theorem genericPowerSumBasis_apply {N d : ℕ} (h : d ≤ N) (r : d.Partition) :
    genericPowerSumBasis N d h r = powerSumVector N r := by
  exact powerSumBasis_apply N d h qParameter tParameter one_sub_qParameter_pow_ne_zero
    one_sub_tParameter_pow_ne_zero _ r

/-- A stable finite Macdonald vector, indexed by a partition of its degree. -/
def stableMacdonaldVector {N d : ℕ} (h : d ≤ N) (p : d.Partition) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d :=
  finiteHomogeneousEquiv N d (macdonaldPBasis N d ⟨partitionIndex N p, degree_partitionIndex h p⟩)

theorem coe_stableMacdonaldVector {N d : ℕ} (h : d ≤ N) (p : d.Partition) :
    (stableMacdonaldVector h p : MvPolynomial (Fin N) QTField) =
      diagramMacdonaldP N (ofPartition p) := by
  have hHeight := (colLen_zero_le_card (ofPartition p)).trans ((card_ofPartition p).le.trans h)
  rw [diagramMacdonaldP, ite_eq_left hHeight]
  exact coe_macdonaldPBasis N d ⟨partitionIndex N p, degree_partitionIndex h p⟩

private theorem restrictLast_psum {N r : ℕ} (hr : 0 < r) :
    restrictLast (psum (Fin (N + 1)) QTField r) = psum (Fin N) QTField r := by
  simp only [psum, map_sum, map_pow]
  rw [Fin.sum_univ_castSucc]
  simp [restrictLast_X_castSucc, restrictLast_X_last, hr.ne']

private theorem restrictLast_psumPart {N d : ℕ} (p : d.Partition) :
    restrictLast (psumPart (Fin (N + 1)) QTField p) = psumPart (Fin N) QTField p := by
  rw [psumPart, map_multiset_prod, Multiset.map_map, psumPart]
  congr 1
  apply Multiset.map_congr rfl
  intro r hr
  exact restrictLast_psum (p.parts_pos hr)

/-- The power-sum coordinates of a Macdonald vector, degree by degree. -/
def stableMacdonaldPowerCoords {N d : ℕ} (h : d ≤ N) (p : d.Partition) : d.Partition →₀ QTField :=
  (genericPowerSumBasis N d h).repr (stableMacdonaldVector h p)

private theorem sum_stableMacdonaldPowerCoords {N d : ℕ} (h : d ≤ N) (p : d.Partition) :
    (∑ r, stableMacdonaldPowerCoords h p r • psumPart (Fin N) QTField r) =
      diagramMacdonaldP N (ofPartition p) := by
  have hSum := congrArg Subtype.val ((genericPowerSumBasis N d h).sum_repr (stableMacdonaldVector h p))
  simpa only [stableMacdonaldPowerCoords, Submodule.coe_sum, Submodule.coe_smul,
    genericPowerSumBasis_apply, powerSumVector, coe_stableMacdonaldVector] using hSum

/-- Deleting a variable preserves stable power-sum coordinates. -/
theorem stableMacdonaldPowerCoords_succ {N d : ℕ} (h : d ≤ N) (p : d.Partition) :
    stableMacdonaldPowerCoords (h.trans (Nat.le_succ N)) p = stableMacdonaldPowerCoords h p := by
  have hSum := congrArg (restrictLast (K := QTField))
    (sum_stableMacdonaldPowerCoords (h.trans (Nat.le_succ N)) p)
  simp only [map_sum, map_smul, restrictLast_psumPart, restrictLast_diagramMacdonaldP] at hSum
  let b := genericPowerSumBasis N d h
  have hEq : (∑ r, stableMacdonaldPowerCoords (h.trans (Nat.le_succ N)) p r • b r) =
      stableMacdonaldVector h p := by
    apply Subtype.ext
    simpa only [b, Submodule.coe_sum, Submodule.coe_smul, genericPowerSumBasis_apply,
      powerSumVector, coe_stableMacdonaldVector] using hSum
  apply Finsupp.ext
  intro r
  simpa only [b, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, stableMacdonaldPowerCoords] using
      congrArg (fun v ↦ b.repr v r) hEq

def plethysticPartPolynomial (t : QTField) {d : ℕ} (r : d.Partition) :
    Polynomial QTField :=
  (r.parts.map fun a ↦ (1 - Polynomial.X ^ a) * Polynomial.C ((1 - t ^ a)⁻¹)).prod

theorem eval_plethysticPartPolynomial (t u : QTField) {d : ℕ} (r : d.Partition) :
    (plethysticPartPolynomial t r).eval u = plethysticPartsValue t u r.parts := by
  unfold plethysticPartPolynomial plethysticPartsValue
  rw [← Polynomial.coe_evalRingHom, map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp [plethysticPowerValue, div_eq_mul_inv]

/-- Plethystic evaluation `P_p[(1-u)/(1-t)]`, as a polynomial in `u`. -/
def stablePrincipalPolynomial {d : ℕ} (p : d.Partition) : Polynomial QTField :=
  ∑ r, stableMacdonaldPowerCoords (le_refl d) p r • plethysticPartPolynomial tParameter r

theorem stablePrincipalPolynomial_eq_sum {N d : ℕ} (h : d ≤ N) (p : d.Partition) :
    stablePrincipalPolynomial p =
      ∑ r, stableMacdonaldPowerCoords h p r • plethysticPartPolynomial tParameter r := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hn ih =>
    rw [stableMacdonaldPowerCoords_succ hn, ← ih]

theorem eval_stablePrincipalPolynomial_eq_sum {N d : ℕ} (h : d ≤ N) (p : d.Partition)
    (u : QTField) : (stablePrincipalPolynomial p).eval u =
      ∑ r, stableMacdonaldPowerCoords h p r * plethysticPartsValue tParameter u r.parts := by
  rw [stablePrincipalPolynomial_eq_sum h, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, eval_plethysticPartPolynomial,
    smul_eq_mul]

/-- The stable polynomial specializes at `t^N` to evaluation in the geometric alphabet. -/
theorem eval_stablePrincipalPolynomial_power {N d : ℕ} (h : d ≤ N) (p : d.Partition) :
    (stablePrincipalPolynomial p).eval (tParameter ^ N) =
      eval (principalAlphabet tParameter N) (diagramMacdonaldP N (ofPartition p)) := by
  rw [stablePrincipalPolynomial_eq_sum h, ← sum_stableMacdonaldPowerCoords h,
    ← Polynomial.coe_evalRingHom, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, eval_plethysticPartPolynomial,
    MvPolynomial.smul_eq_C_mul, map_mul, eval_C, smul_eq_mul, eval_psumPart_principalAlphabet]
  intro a ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (r.parts_pos ha).ne'
  exact one_sub_tParameter_pow_ne_zero n

private theorem prod_cells_eq_prod_rows {M : Type*} [CommMonoid M]
    (D : YoungDiagram) {N : ℕ} (h : D.colLen 0 ≤ N) (f : ℕ × ℕ → M) :
    ∏ s ∈ D.cells, f s = ∏ i : Fin N, ∏ j ∈ Finset.range (D.rowLen i), f (i, j) := by
  have hRows : ∀ c ∈ D.cells, c.1 ∈ Finset.range N := by
    intro c hc
    have hb : c.1 < D.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (D.up_left_mem (le_refl _) (Nat.zero_le _) hc)
    exact Finset.mem_range.mpr (hb.trans_le h)
  rw [← Finset.prod_fiberwise_of_maps_to hRows f,
    Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ ∏ j ∈ Finset.range (D.rowLen i), f (i, j))]
  apply Finset.prod_congr rfl
  intro i _
  let rowEmbedding : ℕ ↪ ℕ × ℕ := ⟨Prod.mk i, fun _ _ he ↦ congrArg Prod.snd he⟩
  have hFiber : D.cells.filter (fun s : ℕ × ℕ ↦ s.1 = i) =
      (Finset.range (D.rowLen i)).map rowEmbedding := by
    ext s
    rcases s with ⟨k, l⟩
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨hc, rfl⟩
      exact ⟨l, YoungDiagram.mem_iff_lt_rowLen.mp hc, rfl⟩
    · rintro ⟨j, hj, heq⟩
      change (i, j) = (k, l) at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj, rfl⟩
  rw [hFiber, Finset.prod_map]
  rfl

/-- The cell numerator of principal evaluation as a polynomial in the plethystic parameter. -/
def cellNumeratorPolynomial (q t : QTField) (D : YoungDiagram) : Polynomial QTField :=
  ∏ s ∈ D.cells, (Polynomial.C (t ^ s.1) - Polynomial.C (q ^ s.2) * Polynomial.X)

theorem eval_cellNumeratorPolynomial (q t u : QTField) (D : YoungDiagram) :
    (cellNumeratorPolynomial q t D).eval u = ∏ s ∈ D.cells, cellNumerator q t u s := by
  rw [cellNumeratorPolynomial, ← Polynomial.coe_evalRingHom, map_prod]
  simp [cellNumerator, Polynomial.coe_evalRingHom]

open Nat.PartitionVector.Macdonald in
private theorem eval_diagramMacdonaldP_eq_cell_form (D : YoungDiagram) {N : ℕ}
    (h : D.colLen 0 ≤ N) :
    eval (principalAlphabet tParameter N) (diagramMacdonaldP N D) =
      (∏ s ∈ D.cells, cellNumerator qParameter tParameter (tParameter ^ N) s) /
        diagramLowerProduct D := by
  have hGrid : principalAlphabet tParameter N = _root_.Macdonald.pieriGrid 0 := by
    funext i
    simp [principalAlphabet, Nat.PartitionVector.Macdonald.grid, Fin.val_rev, tParameter, tPolynomial,
      macdonaldParamT, Nat.sub_sub, Nat.add_comm]
  rw [diagramMacdonaldP, ite_eq_left h, hGrid, eval_pieriGrid_zero_macdonaldP_eq_product_hook_rows,
    youngDiagram_partitionVectorOfDiagram _ h, diagramLowerProduct, prod_cells_eq_prod_rows D h,
    prod_cells_eq_prod_rows D h]
  simp only [partitionVectorOfDiagram_apply, nStatistic]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [specializationPochhammer, ← Finset.prod_div_distrib]
  rw [show tParameter ^ (i.val * D.rowLen i) =
      ∏ j ∈ Finset.range (D.rowLen i), tParameter ^ i.val from by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul]]
  rw [← Finset.prod_mul_distrib]
  rw [← Finset.prod_div_distrib (fun j ↦ cellNumerator qParameter tParameter (tParameter ^ N) (i, j))]
  apply Finset.prod_congr rfl
  intro j _
  change tParameter ^ i.val * ((1 - qParameter ^ j * tParameter ^ (N - i.val)) /
    hookLower (hook D (i.val, j))) =
    (tParameter ^ i.val - qParameter ^ j * tParameter ^ N) / hookLower (hook D (i.val, j))
  rw [← mul_div_assoc]
  congr 1
  rw [mul_sub, mul_one, mul_left_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.isLt)]

/-- Stable principal specialization is the product of the cell numerators
divided by the product of the lower hooks. -/
theorem stablePrincipalPolynomial_eq_cell_form {d : ℕ} (p : d.Partition) :
    stablePrincipalPolynomial p =
      (diagramLowerProduct (ofPartition p))⁻¹ • cellNumeratorPolynomial qParameter tParameter
        (ofPartition p) := by
  apply Polynomial.eq_of_infinite_eval_eq
  let atPower (n : ℕ) := tParameter ^ (d + n)
  have hInj : Function.Injective atPower := by
    intro i j hij
    have hp : qParameter ^ (0 : ℕ) * tParameter ^ (d + i) =
        qParameter ^ (0 : ℕ) * tParameter ^ (d + j) := by simpa [atPower] using hij
    exact Nat.add_left_cancel (congrArg Prod.snd
      (_root_.Macdonald.powerPairInjective_macdonaldParam hp : (0, d + i) = (0, d + j)))
  apply (Set.infinite_range_of_injective hInj).mono
  rintro _ ⟨n, rfl⟩
  have hn : d ≤ d + n := Nat.le_add_right _ _
  have hHeight := (colLen_zero_le_card (ofPartition p)).trans ((card_ofPartition p).le.trans hn)
  change (stablePrincipalPolynomial p).eval (tParameter ^ (d + n)) = _
  rw [eval_stablePrincipalPolynomial_power hn, eval_diagramMacdonaldP_eq_cell_form _ hHeight,
    Polynomial.eval_smul, eval_cellNumeratorPolynomial]
  exact div_eq_inv_mul _ _

/-- The principal evaluation polynomial after coefficientwise parameter exchange. -/
def swappedPrincipalPolynomial {d : ℕ} (p : d.Partition) : Polynomial QTField :=
  (stablePrincipalPolynomial p).map swapQTParameters.toRingHom

theorem eval_stablePrincipalPolynomial_eq_cell_form {d : ℕ} (p : d.Partition) (u : QTField) :
    (stablePrincipalPolynomial p).eval u =
      (∏ s ∈ (ofPartition p).cells, cellNumerator qParameter tParameter u s) /
        diagramLowerProduct (ofPartition p) := by
  rw [stablePrincipalPolynomial_eq_cell_form, Polynomial.eval_smul, eval_cellNumeratorPolynomial,
    smul_eq_mul, div_eq_inv_mul]

theorem eval_swappedPrincipalPolynomial_eq_cell_form {d : ℕ} (p : d.Partition) (u : QTField) :
    (swappedPrincipalPolynomial p).eval u =
      (∏ s ∈ (ofPartition p).cells, cellNumerator tParameter qParameter u s) /
        diagramUpperProduct (ofPartition p).transpose := by
  have hMap {a : QTField} (f : Polynomial QTField) :
      (a • f).map swapQTParameters.toRingHom =
        swapQTParameters a • f.map swapQTParameters.toRingHom := by
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.map_mul, Polynomial.map_C]
    rfl
  rw [swappedPrincipalPolynomial, stablePrincipalPolynomial_eq_cell_form, hMap]
  have hCell : (cellNumeratorPolynomial qParameter tParameter (ofPartition p)).map
      swapQTParameters.toRingHom = cellNumeratorPolynomial tParameter qParameter (ofPartition p) := by
    unfold cellNumeratorPolynomial
    rw [Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro s _
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
    simp [RingEquiv.toRingHom_eq_coe, map_pow]
  rw [hCell, Polynomial.eval_smul, eval_cellNumeratorPolynomial, smul_eq_mul, div_eq_inv_mul]
  simp only [map_inv₀, swapQTParameters_diagramLowerProduct]

/-- The transposed numerator has a nonzero value where `u = q⁻¹`. -/
theorem swappedCellNumeratorProduct_at_qInv_ne_zero (D : YoungDiagram) :
    ∏ s ∈ D.cells, cellNumerator tParameter qParameter qParameter⁻¹ s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨i, j⟩ _ hZero
  have hPow : qParameter ^ i = tParameter ^ j * qParameter⁻¹ := sub_eq_zero.mp hZero
  have hCancel := congrArg (· * qParameter) hPow
  rw [mul_assoc, inv_mul_cancel₀ qParameter_ne_zero, mul_one, ← pow_succ] at hCancel
  have hPair : qParameter ^ (i + 1) * tParameter ^ (0 : ℕ) =
      qParameter ^ (0 : ℕ) * tParameter ^ j := by simpa using hCancel
  have hBad : i + 1 = 0 := congrArg Prod.fst
    (_root_.Macdonald.powerPairInjective_macdonaldParam hPair : (i + 1, 0) = (0, j))
  omega

end QtSelection.Macdonald
