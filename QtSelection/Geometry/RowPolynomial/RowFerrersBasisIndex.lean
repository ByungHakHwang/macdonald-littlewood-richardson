import QtSelection.Geometry.RowPolynomial.AtlasCycle
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.StandardCharts

/-!
# Indexing the Ferrers basis by rows and last cells
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart.Atlas

universe u

variable {R : Type u} [CommRing R] {height n s : ℕ} (rows : RowPolynomials R height)

private abbrev RowIndex := Σ i : Fin height, Fin (rows.polynomial i).natDegree

local notation "Cell" => RowIndex rows

private def cellWord (c : Cell) : ℕ × ℕ := (c.2.val, c.1.val)

private theorem cellWord_injective : Function.Injective (cellWord rows) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hi : i = i' := Fin.ext (congrArg Prod.snd h)
  subst i'
  have hj : j = j' := Fin.ext (congrArg Prod.fst h)
  subst j'
  rfl

variable (D : FerrersIndex.{u} n)
variable (hDegree : ∀ i, (rows.polynomial i).natDegree = D.down.val.rowLen i)

private def labelCell (label : OrderedLabel.{u} n) : Cell := by
  let a := ferrersWords D label
  have hmem : a.swap ∈ D.down.val.cells :=
    (mem_range_ferrersWords_iff D a).mp ⟨label, rfl⟩
  have hcol : a.1 < (rows.polynomial a.2).natDegree := by
    rw [hDegree]
    exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
  have hrow : a.2 < height := by
    by_contra! h
    rw [rows.tail_eq_one _ h, Polynomial.natDegree_one] at hcol
    exact Nat.not_lt_zero _ hcol
  exact ⟨⟨a.2, hrow⟩, ⟨a.1, hcol⟩⟩

private theorem cellWord_labelCell (label : OrderedLabel.{u} n) :
    cellWord rows (labelCell rows D hDegree label) = ferrersWords D label := by
  simp only [labelCell, cellWord, Prod.eta]

/-- The order of labels on the Ferrers chart is identified with the
row and horizontal degree of each monomial in the row-polynomial basis. -/
def rowCellIndexEquiv : OrderedLabel.{u} n ≃ Cell := by
  apply Equiv.ofBijective (labelCell rows D hDegree)
  constructor
  · intro a b h
    apply ferrersWords_injective D
    simpa only [cellWord_labelCell] using congrArg (cellWord rows) h
  · rintro ⟨i, j⟩
    have hmem : (i.val, j.val) ∈ D.down.val.cells := by
      apply YoungDiagram.mem_iff_lt_rowLen.mpr
      rw [← hDegree]
      exact j.isLt
    obtain ⟨a, ha⟩ := (mem_range_ferrersWords_iff D (j.val, i.val)).mpr hmem
    refine ⟨a, cellWord_injective rows ?_⟩
    rw [cellWord_labelCell]
    exact ha

/-- The Ferrers word reads the horizontal and vertical indices of its row cell. -/
theorem ferrersWords_rowCellIndexEquiv (label : OrderedLabel.{u} n) :
    ferrersWords D label =
      ((rowCellIndexEquiv rows D hDegree label).2.val, (rowCellIndexEquiv rows D hDegree label).1.val) :=
  (cellWord_labelCell rows D hDegree label).symm

@[simp] theorem ferrersWords_rowCellIndexEquiv_symm (c : Cell) :
    ferrersWords D ((rowCellIndexEquiv rows D hDegree).symm c) = (c.2.val, c.1.val) := by
  rw [ferrersWords_rowCellIndexEquiv rows D hDegree, Equiv.apply_symm_apply]

/-- Distinct selected rows give distinct last-cell labels. -/
def rowLastLabelEmbedding (sel : Fin s ↪ Fin height)
    (hPos : ∀ i, 0 < (rows.polynomial (sel i)).natDegree) : Fin s ↪ OrderedLabel.{u} n :=
  (⟨fun i ↦ (⟨sel i, ⟨(rows.polynomial (sel i)).natDegree - 1, Nat.sub_lt (hPos i) Nat.one_pos⟩⟩ : Cell),
      fun _ _ h ↦ sel.injective (congrArg Sigma.fst h)⟩ : Fin s ↪ Cell).trans
    (rowCellIndexEquiv rows D hDegree).symm.toEmbedding

@[simp] theorem rowCellIndexEquiv_rowLastLabelEmbedding (sel : Fin s ↪ Fin height)
    (hPos : ∀ i, 0 < (rows.polynomial (sel i)).natDegree) (i : Fin s) :
    rowCellIndexEquiv rows D hDegree (rowLastLabelEmbedding rows D hDegree sel hPos i) =
      ⟨sel i, ⟨(rows.polynomial (sel i)).natDegree - 1, Nat.sub_lt (hPos i) Nat.one_pos⟩⟩ := by
  unfold rowLastLabelEmbedding
  rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  rfl

@[simp] theorem ferrersWords_rowLastLabelEmbedding (sel : Fin s ↪ Fin height)
    (hPos : ∀ i, 0 < (rows.polynomial (sel i)).natDegree) (i : Fin s) :
    ferrersWords D (rowLastLabelEmbedding rows D hDegree sel hPos i) =
      ((rows.polynomial (sel i)).natDegree - 1, (sel i).val) := by
  rw [ferrersWords_rowCellIndexEquiv rows D hDegree, rowCellIndexEquiv_rowLastLabelEmbedding]

/-- A label is selected exactly when its row is selected and it is the last
cell of that row. -/
theorem mem_range_rowLastLabelEmbedding_iff (sel : Fin s ↪ Fin height)
    (hPos : ∀ i, 0 < (rows.polynomial (sel i)).natDegree) (label : OrderedLabel.{u} n) :
    label ∈ Set.range (rowLastLabelEmbedding rows D hDegree sel hPos) ↔
      let c := rowCellIndexEquiv rows D hDegree label
      c.1 ∈ Set.range sel ∧ c.2.val + 1 = (rows.polynomial c.1).natDegree := by
  let e := rowCellIndexEquiv rows D hDegree
  let c := e label
  change _ ↔ c.1 ∈ Set.range sel ∧ c.2.val + 1 = (rows.polynomial c.1).natDegree
  constructor
  · rintro ⟨i, rfl⟩
    dsimp only [c, e]
    rw [rowCellIndexEquiv_rowLastLabelEmbedding]
    exact ⟨⟨i, rfl⟩, Nat.sub_add_cancel (hPos i)⟩
  · rintro ⟨⟨i, hi⟩, hLast⟩
    refine ⟨i, e.injective ?_⟩
    change rowCellIndexEquiv rows D hDegree (rowLastLabelEmbedding rows D hDegree sel hPos i) = c
    rw [rowCellIndexEquiv_rowLastLabelEmbedding]
    apply cellWord_injective rows
    change ((rows.polynomial (sel i)).natDegree - 1, (sel i).val) = (c.2.val, c.1.val)
    apply Prod.ext
    · have hDeg := congrArg (fun i : Fin height ↦ (rows.polynomial i).natDegree) hi
      change (rows.polynomial (sel i)).natDegree - 1 = c.2.val
      change (rows.polynomial (sel i)).natDegree = (rows.polynomial c.1).natDegree at hDeg
      omega
    · exact congrArg Fin.val hi

open Classical in
/-- Enumerate the selected last-cell labels followed by the complementary
labels, preserving the given order of the selected rows. -/
theorem exists_rowLastLabelSplit (sel : Fin s ↪ Fin height)
    (hPos : ∀ i, 0 < (rows.polynomial (sel i)).natDegree) :
    ∃ (t : ℕ) (e : Fin s ⊕ Fin t ≃ OrderedLabel.{u} n),
      (∀ i, e (Sum.inl i) = rowLastLabelEmbedding rows D hDegree sel hPos i) ∧
      (∀ i, let c := rowCellIndexEquiv rows D hDegree (e (Sum.inl i))
        c.1 = sel i ∧ c.2.val + 1 = (rows.polynomial c.1).natDegree) ∧
      ∀ i, let c := rowCellIndexEquiv rows D hDegree (e (Sum.inr i))
        ¬ (c.1 ∈ Finset.univ.map sel ∧ c.2.val + 1 = (rows.polynomial c.1).natDegree) := by
  let f := rowLastLabelEmbedding rows D hDegree sel hPos
  let M : Set (OrderedLabel.{u} n) := Set.range f
  let e₁ : Fin s ≃ M := Equiv.ofInjective f f.injective
  let t := Fintype.card (Mᶜ : Set (OrderedLabel.{u} n))
  let e₂ : Fin t ≃ (Mᶜ : Set (OrderedLabel.{u} n)) := (Fintype.equivFin _).symm
  let e := (e₁.sumCongr e₂).trans (Equiv.Set.sumCompl M)
  have hLeft (i : Fin s) : e (Sum.inl i) = f i := rfl
  refine ⟨t, e, hLeft, ?_, ?_⟩
  · intro i
    dsimp only
    rw [hLeft i]
    dsimp only [f]
    rw [rowCellIndexEquiv_rowLastLabelEmbedding]
    exact ⟨rfl, Nat.sub_add_cancel (hPos i)⟩
  · intro i
    dsimp only
    have hRight : e (Sum.inr i) ∉ M := by
      change (e₂ i).val ∉ M
      exact (e₂ i).property
    rintro ⟨hSelected, hLast⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hSelected
    exact hRight ((mem_range_rowLastLabelEmbedding_iff rows D hDegree sel hPos _).mpr
      ⟨⟨j, hj⟩, hLast⟩)

end QtSelection.Geometry.RowPolynomials
