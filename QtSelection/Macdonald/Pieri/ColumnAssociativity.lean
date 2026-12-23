import QtSelection.Macdonald.Pieri.VerticalRule
import QtSelection.Macdonald.Duality.ConjugateIndex
import QtSelection.Macdonald.StableClassicalLR

/-!
# A two-step stable Pieri expansion
-/

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial PartitionDivision.Macdonald YoungDiagram

private abbrev stableVector (N : ℕ) (D : YoungDiagram) :=
  basis N (partitionVectorOfDiagram N D)

private theorem ofPartition_cast {d e : ℕ} (h : d = e) (p : d.Partition) :
    ofPartition (cast (congrArg Nat.Partition h) p) = ofPartition p := by
  subst e
  rfl

private theorem stableVector_product (N : ℕ) (A B : YoungDiagram) (h : A.card + B.card ≤ N) :
    stableVector N A * stableVector N B =
      ∑ D : (A.card + B.card).Partition,
        stableStructureCoeff A B (ofPartition D) • stableVector N (ofPartition D) := by
  classical
  let a := partitionVectorOfDiagram N A
  let b := partitionVectorOfDiagram N B
  have hA : A.colLen 0 ≤ N := (colLen_zero_le_card A).trans (by omega)
  have hB : B.colLen 0 ≤ N := (colLen_zero_le_card B).trans (by omega)
  have ha : partitionVectorDegree a = A.card := by
    rw [← card_youngDiagram_eq_partitionVectorDegree, youngDiagram_partitionVectorOfDiagram A hA]
  have hb : partitionVectorDegree b = B.card := by
    rw [← card_youngDiagram_eq_partitionVectorDegree, youngDiagram_partitionVectorOfDiagram B hB]
  let d := partitionVectorDegree a + partitionVectorDegree b
  have hd : d = A.card + B.card := by dsimp [d]; rw [ha, hb]
  let I := {v : Nat.PartitionVector N // partitionVectorDegree v = d}
  let _ : Fintype I := Fintype.ofFinite I
  let E : (A.card + B.card).Partition ≃ I :=
    (Equiv.cast (congrArg Nat.Partition hd.symm)).trans (stablePartitionVectorEquiv (hd ▸ h))
  have hE (p : (A.card + B.card).Partition) :
      (E p).val = partitionVectorOfDiagram N (ofPartition p) := by
    change partitionVectorOfDiagram N (ofPartition (cast (congrArg Nat.Partition hd.symm) p)) = _
    rw [ofPartition_cast hd.symm]
  have hExpansion : basis N a * basis N b =
      ∑ i : I, structureCoeff a b i.val • basis N i.val := by
    apply Subtype.val_injective
    have hsum := (macdonaldPBasis N d).sum_repr (homogeneousProduct a b)
    have hval := congrArg (fun p : symmetricHomogeneousSubmodule CoefficientField (Fin N) d =>
      (p : MvPolynomial (Fin N) CoefficientField)) hsum
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, coe_macdonaldPBasis] at hval
    change _ = macdonaldP a * macdonaldP b at hval
    rw [MulMemClass.coe_mul, coe_basis, coe_basis, ← hval]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, coe_basis,
      structureCoeff_eq_homogeneous_coord]
    rfl
  change basis N a * basis N b = _
  rw [hExpansion, ← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hE, structureCoeff_ofDiagram_eq_stable]
  exact max_le hA (max_le hB ((colLen_zero_le_card _).trans ((card_ofPartition p).le.trans h)))

/-- The stable output coefficient of a product with two column factors can be
computed by either order of grouping. -/
theorem stableStructureCoeff_assoc_columns (A C : YoungDiagram) (r s : ℕ)
    (hC : C.card = A.card + r + s) :
    (∑ D : (A.card + r).Partition,
      stableStructureCoeff A (LR.rowShape r).transpose (ofPartition D) *
        stableStructureCoeff (ofPartition D) (LR.rowShape s).transpose C) =
    ∑ E : (r + s).Partition,
      stableStructureCoeff (LR.rowShape r).transpose (LR.rowShape s).transpose (ofPartition E) *
        stableStructureCoeff A (ofPartition E) C := by
  classical
  let N := A.card + r + s
  let B := (LR.rowShape r).transpose
  let D := (LR.rowShape s).transpose
  have hB : B.card = r := by simp [B]
  have hD : D.card = s := by simp [D]
  let P := stableVector N
  let coeff : symmetricSubalgebra (Fin N) CoefficientField →ₗ[CoefficientField] CoefficientField :=
    Finsupp.lapply (partitionVectorOfDiagram N C) ∘ₗ (basis N).repr.toLinearMap
  have hCoeff (U V : YoungDiagram) (hu : U.card ≤ N) (hv : V.card ≤ N) :
      coeff (P U * P V) = stableStructureCoeff U V C := by
    change structureCoeff (partitionVectorOfDiagram N U) (partitionVectorOfDiagram N V)
      (partitionVectorOfDiagram N C) = _
    exact structureCoeff_ofDiagram_eq_stable U V C N
      (max_le ((colLen_zero_le_card U).trans hu)
        (max_le ((colLen_zero_le_card V).trans hv) ((colLen_zero_le_card C).trans_eq hC)))
  have h₁ : A.card + B.card ≤ N := by dsimp [N]; omega
  have h₂ : B.card + D.card ≤ N := by dsimp [N]; omega
  have hLeft := stableVector_product N A B h₁
  have hRight := stableVector_product N B D h₂
  have hLeft' : P A * P B =
      ∑ i : (A.card + r).Partition, stableStructureCoeff A B (ofPartition i) • P (ofPartition i) := by
    convert hLeft using 1
    rw [hB]
  have hRight' : P B * P D =
      ∑ i : (r + s).Partition, stableStructureCoeff B D (ofPartition i) • P (ofPartition i) := by
    convert hRight using 1
    rw [hB, hD]
  calc
    _ = coeff ((P A * P B) * P D) := by
      rw [hLeft', Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_mul_assoc, map_smul, hCoeff, smul_eq_mul]
      · rw [card_ofPartition]; dsimp [N]; omega
      · dsimp [N]; omega
    _ = coeff (P A * (P B * P D)) := congrArg coeff (mul_assoc _ _ _)
    _ = _ := by
      rw [hRight', Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.mul_smul_comm, map_smul, hCoeff, smul_eq_mul]
      · dsimp [N]; omega
      · rw [card_ofPartition]; dsimp [N]; omega

private theorem sum_partitions_eq_sum_diagrams {n : ℕ} (S : Finset YoungDiagram)
    (hS : ∀ D ∈ S, D.card = n) (f : YoungDiagram → CoefficientField)
    (hzero : ∀ D, D.card = n → D ∉ S → f D = 0) :
    (∑ p : n.Partition, f (ofPartition p)) = ∑ D ∈ S, f D := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : n.Partition ↦ ofPartition p ∈ S)]
  have hzero' : (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ ofPartition p ∉ S),
      f (ofPartition p)) = 0 := Finset.sum_eq_zero (fun p hp ↦
        hzero (ofPartition p) (card_ofPartition p) (Finset.mem_filter.mp hp).2)
  rw [hzero', add_zero]
  apply Finset.sum_bij (fun p _ ↦ ofPartition p)
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p _ q _ heq
    exact ofPartition_injective heq
  · intro D hD
    refine ⟨D.toPartition (hS D hD), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa using hD
    · exact ofPartition_toPartition _
  · intros
    rfl

/-- In a two-step column product, only diagrams satisfying the two
vertical-strip conditions can contribute. -/
theorem stableStructureCoeff_assoc_columns_sparse (A C : YoungDiagram) (r s : ℕ)
    (hC : C.card = A.card + r + s) (S T : Finset YoungDiagram)
    (hS : ∀ D ∈ S, D.card = A.card + r)
    (hT : ∀ D ∈ T, D.card = r + s)
    (hleft : ∀ D, D.card = A.card + r → A ≤ D → (∀ i, D.rowLen i ≤ A.rowLen i + 1) →
      D ≤ C → (∀ i, C.rowLen i ≤ D.rowLen i + 1) → D ∈ S)
    (hright : ∀ D, D.card = r + s → (LR.rowShape r).transpose ≤ D →
      (∀ i, D.rowLen i ≤ (LR.rowShape r).transpose.rowLen i + 1) → D ∈ T) :
    (∑ D ∈ S, stableStructureCoeff A (LR.rowShape r).transpose D *
      stableStructureCoeff D (LR.rowShape s).transpose C) =
    ∑ D ∈ T, stableStructureCoeff (LR.rowShape r).transpose (LR.rowShape s).transpose D *
      stableStructureCoeff A D C := by
  rw [← sum_partitions_eq_sum_diagrams S hS, ← sum_partitions_eq_sum_diagrams T hT]
  · exact stableStructureCoeff_assoc_columns A C r s hC
  · intro D hD hNot
    by_contra hn
    obtain ⟨hLe, hVert, _⟩ := stableStructureCoeff_column_ne_zero_iff.mp (left_ne_zero_of_mul hn)
    exact hNot (hright D hD hLe hVert)
  · intro D hD hNot
    by_contra hn
    obtain ⟨hLe, hVert, _⟩ := stableStructureCoeff_column_ne_zero_iff.mp (left_ne_zero_of_mul hn)
    obtain ⟨hLe', hVert', _⟩ := stableStructureCoeff_column_ne_zero_iff.mp (right_ne_zero_of_mul hn)
    exact hNot (hleft D hD hLe hVert hLe' hVert')

/-- A containment with sizes differing by one has a unique additional cell. -/
theorem cells_insert_of_le_of_card_succ {A D : YoungDiagram} (hLe : A ≤ D)
    (hcard : D.card = A.card + 1) :
    ∃ c ∈ D.cells \ A.cells, D.cells = insert c A.cells := by
  have hs : A.cells ⊆ D.cells := cells_subset_iff.mpr hLe
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (D.cells \ A.cells).card = 1 by
    rw [Finset.card_sdiff_of_subset hs]
    change D.card - A.card = 1
    omega)
  exact ⟨c, by rw [hc]; simp, by rw [← Finset.sdiff_union_of_subset hs, hc, Finset.singleton_union]⟩

/-- The predecessors of a diagram differing in size by one are obtained
by erasing a cell which is maximal in the diagram. -/
theorem cells_predecessor_of_le_of_card_succ {A D : YoungDiagram} (hLe : A ≤ D)
    (hcard : D.card = A.card + 1) :
    ∃ c ∈ D.cells, D.cells.erase c = A.cells ∧
      ∀ p ∈ D.cells, c.1 ≤ p.1 → c.2 ≤ p.2 → c = p := by
  obtain ⟨c, hc, hEq⟩ := cells_insert_of_le_of_card_succ hLe hcard
  obtain ⟨hcD, hcA⟩ := Finset.mem_sdiff.mp hc
  refine ⟨c, hcD, ?_, ?_⟩
  · rw [hEq, Finset.erase_insert hcA]
  · intro p hp h1 h2
    rw [hEq, Finset.mem_insert] at hp
    exact hp.elim Eq.symm fun hpA ↦ (hcA (A.up_left_mem h1 h2 hpA)).elim

/-- A one-cell extension of a column adds the cell below it or
immediately to the right of its top cell. -/
theorem cells_oneBoxExtension_column {r : ℕ} {D : YoungDiagram}
    (hLe : (LR.rowShape r).transpose ≤ D) (hcard : D.card = r + 1) :
    D = (LR.rowShape (r + 1)).transpose ∨
      D.cells = insert (0, 1) (LR.rowShape r).transpose.cells := by
  let B := (LR.rowShape r).transpose
  have hmem (n i j : ℕ) : (i,j) ∈ (LR.rowShape n).transpose.cells ↔ i < n ∧ j = 0 := by
    rw [mem_cells, mem_iff_lt_rowLen, rowLen_transpose, LR.rowShape_colLen]
    split_ifs <;> omega
  obtain ⟨⟨i,j⟩, hc, hEq⟩ := cells_insert_of_le_of_card_succ hLe (by simpa using hcard)
  obtain ⟨hcD, hcB⟩ := Finset.mem_sdiff.mp hc
  have hunique {p : ℕ × ℕ} (hpD : p ∈ D.cells) (hpB : p ∉ B.cells) : p = (i,j) := by
    rw [hEq, Finset.mem_insert] at hpD
    exact hpD.resolve_right hpB
  by_cases hj : j = 0
  · have hi : r ≤ i := by simpa [B, hmem, hj] using hcB
    have hPos : (r,0) ∈ D.cells := D.up_left_mem hi (Nat.zero_le _) hcD
    have hStrict : (r,0) ∉ B.cells := by simp [B, hmem]
    have hcell := hunique hPos hStrict
    left
    apply YoungDiagram.ext
    rw [hEq, ← hcell]
    ext p
    rcases p with ⟨a,b⟩
    rw [Finset.mem_insert, hmem, hmem, Prod.mk.injEq]
    omega
  · have hPos : (0,1) ∈ D.cells := D.up_left_mem (Nat.zero_le _) (Nat.pos_of_ne_zero hj) hcD
    have hStrict : (0,1) ∉ B.cells := by simp [B, hmem]
    exact Or.inr (by rw [hEq, hunique hPos hStrict])

/-- A signed hook factorization specializes to one on the diagonal. -/
theorem lrCoefficient_eq_one_of_stableStructureCoeff_eq_hookProduct (A B C : YoungDiagram)
    (β : Hook →₀ ℤ) (h : stableStructureCoeff A B C = hookProduct β) :
    LR.coefficient A B C = 1 := by
  obtain ⟨_, d, _, hd, _, hr⟩ := stableStructureCoeff_regular_with_lrCoefficient A B C
  have heq : diagonalLocalEquiv d = (FirstOrder.localHookProduct β : FirstOrder.DiagonalLocal) := by
    apply FirstOrder.toParameterField_injective
    rw [toParameterField_diagonalLocalEquiv, hd, h, FirstOrder.toParameterField_localHookProduct]
  have hOne := congrArg (fun x : FirstOrder.DiagonalLocal ↦ (FirstOrder.jet x).fst) heq
  rw [FirstOrder.jet_localHookProduct] at hOne
  change FirstOrder.residue (diagonalLocalEquiv d) = 1 at hOne
  rw [residue_diagonalLocalEquiv, hr, map_natCast] at hOne
  exact_mod_cast hOne

end QtSelection.Macdonald
