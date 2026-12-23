import QtSelection.LR.Pieri
import QtSelection.Macdonald.StructureDerivative.BasisJet

/-!
# Stable coefficients in the vertical Pieri rule

The vertical rule in a finite alphabet computes the stable coefficient for a
column input whenever the alphabet contains the diagrams. A diagrammatic
vertical strip is encoded by the differences of its successive row lengths.
-/

noncomputable section

namespace QtSelection.Macdonald

open Nat.PartitionVector.Pieri
open MvPolynomial PartitionDivision PartitionDivision.Macdonald

variable {N r : ℕ}

private theorem partitionVector_column (N r : ℕ) :
    partitionVectorOfDiagram N (LR.rowShape r).transpose = prefixOnes r := by
  apply Nat.PartitionVector.ext
  intro i
  rw [partitionVectorOfDiagram_apply, YoungDiagram.rowLen_transpose, LR.rowShape_colLen,
    prefixOnes_apply]

/-- The stable Macdonald coefficient of a legal vertical strip is its row-pair
Pieri coefficient. The right diagram is a column of the length of the strip. -/
theorem stableStructureCoeff_verticalStrip (hr : r ≤ N) (lam : Nat.PartitionVector N)
    (δ : Strip N) (hδ : IsLegal lam δ) (hweight : stripWeight δ = r) :
    stableStructureCoeff (youngDiagram lam) (LR.rowShape r).transpose
      (youngDiagram (addStrip lam δ)) = pieriCoefficient qParameter tParameter lam δ := by
  have hN : requiredVariables (youngDiagram lam) (LR.rowShape r).transpose
      (youngDiagram (addStrip lam δ)) ≤ N := by
    unfold requiredVariables
    rw [YoungDiagram.colLen_transpose, LR.rowShape_rowLen, ite_eq_left rfl]
    exact max_le (colLen_zero_youngDiagram_le _) (max_le hr (colLen_zero_youngDiagram_le _))
  rw [← structureCoeff_ofDiagram_eq_stable _ _ _ N hN, partitionIndex_youngDiagram,
    partitionIndex_youngDiagram, partitionVector_column, structureCoeff_verticalStrip hr lam δ hδ
      hweight]
  rfl

/-- A vertical strip of diagrams of prescribed size determines a legal
row increment with that weight in any alphabet containing both diagrams. -/
theorem exists_legalStrip_of_diagram {lam nu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ N) (hnu : nu.colLen 0 ≤ N) (hle : lam ≤ nu)
    (hvert : ∀ i, nu.rowLen i ≤ lam.rowLen i + 1) (hcard : nu.card = lam.card + r) :
    ∃ δ : Strip N, IsLegal (partitionVectorOfDiagram N lam) δ ∧ stripWeight δ = r ∧
      addStrip (partitionVectorOfDiagram N lam) δ = partitionVectorOfDiagram N nu := by
  let δ : Strip N := fun i =>
    ⟨nu.rowLen i - lam.rowLen i, by have := hvert i; omega⟩
  have hRow (i : Fin N) : lam.rowLen i + (δ i : ℕ) = nu.rowLen i := by
    change lam.rowLen i + (nu.rowLen i - lam.rowLen i) = nu.rowLen i
    exact Nat.add_sub_of_le (rowLen_mono hle i)
  have hδ : IsLegal (partitionVectorOfDiagram N lam) δ := by
    intro i j hij
    change lam.rowLen j + (δ j : ℕ) ≤ lam.rowLen i + (δ i : ℕ)
    rw [hRow, hRow]
    exact nu.rowLen_anti _ _ hij
  have hAdd : addStrip (partitionVectorOfDiagram N lam) δ = partitionVectorOfDiagram N nu := by
    apply Nat.PartitionVector.ext
    intro i
    rw [addStrip_apply_of_legal hδ, partitionVectorOfDiagram_apply, partitionVectorOfDiagram_apply]
    exact hRow i
  refine ⟨δ, hδ, ?_, hAdd⟩
  have hDegree (p : YoungDiagram) (hp : p.colLen 0 ≤ N) :
      partitionVectorDegree (partitionVectorOfDiagram N p) = p.card := by
    rw [← card_youngDiagram_eq_partitionVectorDegree, youngDiagram_partitionVectorOfDiagram p hp]
  have hsum := congrArg (fun f : Fin N → ℕ => ∑ i, f i) (funext hRow)
  rw [Finset.sum_add_distrib] at hsum
  change partitionVectorDegree (partitionVectorOfDiagram N lam) + stripWeight δ =
    partitionVectorDegree (partitionVectorOfDiagram N nu) at hsum
  rw [hDegree lam hlam, hDegree nu hnu, hcard] at hsum
  exact Nat.add_left_cancel hsum

/-- The stable vertical Pieri formula at arbitrary diagram indices, expressed
with the row increment of the chosen alphabet. -/
theorem stableStructureCoeff_verticalStrip_of_diagram {lam nu : YoungDiagram}
    (hr : r ≤ N) (hlam : lam.colLen 0 ≤ N) (hnu : nu.colLen 0 ≤ N) (hle : lam ≤ nu)
    (hvert : ∀ i, nu.rowLen i ≤ lam.rowLen i + 1) (hcard : nu.card = lam.card + r) :
    ∃ δ : Strip N, IsLegal (partitionVectorOfDiagram N lam) δ ∧ stripWeight δ = r ∧
      addStrip (partitionVectorOfDiagram N lam) δ = partitionVectorOfDiagram N nu ∧
      stableStructureCoeff lam (LR.rowShape r).transpose nu =
        pieriCoefficient qParameter tParameter (partitionVectorOfDiagram N lam) δ := by
  obtain ⟨δ, hδ, hweight, hAdd⟩ := exists_legalStrip_of_diagram hlam hnu hle hvert hcard
  refine ⟨δ, hδ, hweight, hAdd, ?_⟩
  have h := stableStructureCoeff_verticalStrip hr (partitionVectorOfDiagram N lam) δ hδ hweight
  rw [hAdd, youngDiagram_partitionVectorOfDiagram lam hlam,
    youngDiagram_partitionVectorOfDiagram nu hnu] at h
  exact h

private theorem exists_legalStrip_of_structureCoeff_ne_zero (hr : r ≤ N)
    (lam nu : Nat.PartitionVector N) (h : structureCoeff lam (prefixOnes r) nu ≠ 0) :
    ∃ δ : Strip N, IsLegal lam δ ∧ stripWeight δ = r ∧ addStrip lam δ = nu := by
  classical
  by_contra! hNoStrip
  apply h
  have hb : basis N lam * basis N (prefixOnes r) =
      ∑ e : Strip N, if IsLegal lam e ∧ stripWeight e = r then
        pieriCoefficient macdonaldParamQ macdonaldParamT lam e • basis N (addStrip lam e)
        else 0 := by
    apply Subtype.val_injective
    rw [MulMemClass.coe_mul, coe_basis, coe_basis, macdonaldP_prefixOnes hr, mul_comm,
      verticalPieri, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp only [SetLike.val_smul, coe_basis, ZeroMemClass.coe_zero]
  have hb' := congrArg (fun f : symmetricSubalgebra (Fin N) CoefficientField =>
    (basis N).repr f nu) hb
  rw [structureCoeff, productCoeff, hb', map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro e _
  split_ifs with he
  · simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ite_eq_right (hNoStrip e he.1 he.2), smul_zero]
  · simp

/-- A nonzero stable coefficient for an elementary symmetric factor forces the
output skew shape to be a vertical strip of the corresponding size. -/
theorem verticalStrip_of_stableStructureCoeff_ne_zero {lam nu : YoungDiagram}
    (h : stableStructureCoeff lam (LR.rowShape r).transpose nu ≠ 0) :
    lam ≤ nu ∧ (∀ i, nu.rowLen i ≤ lam.rowLen i + 1) ∧ nu.card = lam.card + r := by
  let n := requiredVariables lam (LR.rowShape r).transpose nu
  let lamVec := partitionVectorOfDiagram n lam
  let nuVec := partitionVectorOfDiagram n nu
  have hr : r ≤ n := by
    have hm : (LR.rowShape r).transpose.colLen 0 ≤ n :=
      le_max_of_le_right (le_max_left _ _)
    simpa [YoungDiagram.colLen_transpose, LR.rowShape_rowLen] using hm
  have hLa : lam.colLen 0 ≤ n := le_max_left _ _
  have hNu : nu.colLen 0 ≤ n := le_max_of_le_right (le_max_right _ _)
  have hFinite : structureCoeff lamVec (prefixOnes r) nuVec ≠ 0 := by
    rw [← partitionVector_column n r, structureCoeff_ofDiagram_eq_stable _ _ _ n le_rfl]
    exact h
  obtain ⟨e, he, hWeight, hAdd⟩ :=
    exists_legalStrip_of_structureCoeff_ne_zero hr lamVec nuVec hFinite
  have hRow (i : Fin n) : nu.rowLen i = lam.rowLen i + (e i : ℕ) := by
    have hApply := congrArg (fun p : Nat.PartitionVector n => p i) hAdd.symm
    rw [addStrip_apply_of_legal he] at hApply
    exact hApply
  have hBounds (i : ℕ) : lam.rowLen i ≤ nu.rowLen i ∧ nu.rowLen i ≤ lam.rowLen i + 1 := by
    by_cases hi : i < n
    · have hEq := hRow ⟨i, hi⟩
      change nu.rowLen i = lam.rowLen i + (e ⟨i, hi⟩ : ℕ) at hEq
      omega
    · rw [rowLen_eq_zero_of_height lam (hLa.trans (Nat.le_of_not_gt hi)),
        rowLen_eq_zero_of_height nu (hNu.trans (Nat.le_of_not_gt hi))]
      simp
  refine ⟨?_, fun i => (hBounds i).2, ?_⟩
  · intro c hc
    exact YoungDiagram.mem_iff_lt_rowLen.mpr
      ((YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (hBounds c.1).1)
  · have hDegree (p : YoungDiagram) (hp : p.colLen 0 ≤ n) :
        partitionVectorDegree (partitionVectorOfDiagram n p) = p.card := by
      rw [← card_youngDiagram_eq_partitionVectorDegree, youngDiagram_partitionVectorOfDiagram p hp]
    have hsum := congrArg (fun f : Fin n → ℕ => ∑ i, f i) (funext hRow)
    rw [Finset.sum_add_distrib] at hsum
    change partitionVectorDegree (partitionVectorOfDiagram n nu) =
      partitionVectorDegree (partitionVectorOfDiagram n lam) + stripWeight e at hsum
    rwa [hDegree nu hNu, hDegree lam hLa, hWeight] at hsum

end QtSelection.Macdonald
