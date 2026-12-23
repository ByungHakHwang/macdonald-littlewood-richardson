import QtSelection.LR.Horn.Spectra.FlagTableauProducts

/-!
# Column fillings for flag minor products

Arbitrary row selections for the successive minors form a filling of
the shape by columns. Sorting injective columns changes the product
only by a scalar sign. Strictly increasing columns with weakly
increasing adjacent row entries give a semistandard tableau.
-/

noncomputable section

open scoped Matrix
open TauCeti

namespace QtSelection.LR.Horn

variable {n : ℕ} {μ : YoungDiagram}

/-- An array of row selections of the lengths of the diagram's columns. -/
abbrev FlagColumnFilling (n : ℕ) (μ : YoungDiagram) := ∀ j : Fin (μ.rowLen 0), Fin (μ.colLen j) → Fin n

/-- The product of the minors selected by the column filling. -/
def columnFillingFlagProduct (R : Type*) [CommRing R] (h : μ.colLen 0 ≤ n) (C : FlagColumnFilling n μ) :
    MvPolynomial (Fin n × Fin n) R :=
  ∏ j : Fin (μ.rowLen 0), flagPrefixMinor R (tableauColumnHeight_le h j) (C j)

/-- The sum of the selected row indices in a column. -/
def columnFillingSum (C : FlagColumnFilling n μ) (j : Fin (μ.rowLen 0)) : ℕ :=
  ∑ i : Fin (μ.colLen j), (C j i).val

/-- The entries of a filling, extended by zero away from the diagram. -/
def columnFillingEntry (C : FlagColumnFilling n μ) (i j : ℕ) : ℕ :=
  if h : (i,j) ∈ μ then
    (C ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le (μ.rowLen_anti _ _ (Nat.zero_le i))⟩
      ⟨i, YoungDiagram.mem_iff_lt_colLen.mp h⟩).val
  else 0

theorem columnFillingEntry_apply (C : FlagColumnFilling n μ) (j : Fin (μ.rowLen 0)) (i : Fin (μ.colLen j)) :
    columnFillingEntry C i j = (C j i).val := by
  have hc : (i.val,j.val) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr i.isLt
  simp [columnFillingEntry, hc]

/-- Weak inequalities between adjacent boxes suffice for row weak
increase in a column filling of a Young diagram. -/
theorem columnFilling_rowWeak (C : FlagColumnFilling n μ)
    (h : ∀ i j, (i,j+1) ∈ μ → columnFillingEntry C i j ≤ columnFillingEntry C i (j+1))
    (i j₁ j₂ : ℕ) (hle : j₁ ≤ j₂) (hc : (i,j₂) ∈ μ) : columnFillingEntry C i j₁ ≤ columnFillingEntry C i j₂ := by
  induction j₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hprev : (i,j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr
      ((Nat.lt_succ_self j).trans (YoungDiagram.mem_iff_lt_rowLen.mp hc))
    exact (ih hprev).trans (h i j hc)

/-- Strict columns and weak adjacent row inequalities produce a bounded
semistandard tableau with those exact columns. -/
theorem exists_tableau_of_columnFilling (C : FlagColumnFilling n μ) (hcol : ∀ j, StrictMono (C j))
    (hrow : ∀ i j, (i,j+1) ∈ μ → columnFillingEntry C i j ≤ columnFillingEntry C i (j+1)) :
    ∃ T : BoundedSSYT n μ, ∀ j : Fin (μ.rowLen 0), tableauColumnIndex T j = C j := by
  let T : SemistandardYoungTableau μ :=
    { entry := columnFillingEntry C
      row_weak' := fun hj hc ↦ columnFilling_rowWeak C hrow _ _ _ hj.le hc
      col_strict' := fun {i₁ i₂ j} hi hc ↦ by
        let k : Fin (μ.rowLen 0) := ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le
          (μ.rowLen_anti _ _ (Nat.zero_le i₂))⟩
        let r₂ : Fin (μ.colLen k) := ⟨i₂, YoungDiagram.mem_iff_lt_colLen.mp hc⟩
        let r₁ : Fin (μ.colLen k) := ⟨i₁, hi.trans r₂.isLt⟩
        change columnFillingEntry C r₁ k < columnFillingEntry C r₂ k
        rw [columnFillingEntry_apply, columnFillingEntry_apply]
        exact hcol k hi
      zeros' := fun hn ↦ by simp [columnFillingEntry, hn] }
  have hT : ∀ i j : ℕ, (i,j) ∈ μ → T i j < n := by
    intro i j hc
    let k : Fin (μ.rowLen 0) := ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le
      (μ.rowLen_anti _ _ (Nat.zero_le i))⟩
    let r : Fin (μ.colLen k) := ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hc⟩
    change columnFillingEntry C r k < n
    rw [columnFillingEntry_apply]
    exact (C k r).isLt
  refine ⟨⟨T,hT⟩, fun j ↦ ?_⟩
  funext i
  apply Fin.ext
  exact columnFillingEntry_apply C j i

private theorem flagPrefixMinor_eq_zero_of_not_injective {R : Type*} [CommRing R] {r : ℕ} (h : r ≤ n)
    (u : Fin r → Fin n) (hn : ¬ Function.Injective u) : flagPrefixMinor R h u = 0 := by
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hn
  unfold flagPrefixMinor
  exact Matrix.det_zero_of_row_eq hne (funext fun k ↦ by simp [hij])

/-- A repeated row in any of the selected minors makes the product zero. -/
theorem columnFillingFlagProduct_eq_zero_of_repeat {R : Type*} [CommRing R] (h : μ.colLen 0 ≤ n)
    (C : FlagColumnFilling n μ) (j : Fin (μ.rowLen 0)) (hj : ¬ Function.Injective (C j)) :
    columnFillingFlagProduct R h C = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j) (flagPrefixMinor_eq_zero_of_not_injective _ _ hj)

private theorem flagPrefixMinor_comp_perm {R : Type*} [CommRing R] {r : ℕ} (h : r ≤ n)
    (u : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) : flagPrefixMinor R h (u ∘ σ) =
      ((↑(Equiv.Perm.sign σ) : ℤ) : R) • flagPrefixMinor R h u := by
  let M := (flagPrefixFrame h (Matrix.of fun i j ↦ (MvPolynomial.X (i,j) : MvPolynomial (Fin n × Fin n) R))).submatrix u id
  change (M.submatrix σ id).det = _ • M.det
  rw [Matrix.det_permute, Algebra.smul_def, map_intCast]

private theorem exists_increasing_comp_perm {r : ℕ} (u : Fin r → Fin n) (hu : Function.Injective u) :
    ∃ v : Fin r → Fin n, ∃ σ : Equiv.Perm (Fin r), StrictMono v ∧ u = v ∘ σ := by
  let S := Finset.univ.image u
  have hS : S.card = r := by simp [S, Finset.card_image_of_injective _ hu]
  let v := S.orderEmbOfFin hS
  have hrange : Set.range v = Set.range u := by
    rw [Finset.range_orderEmbOfFin]
    simp [S]
  let changeRange : Set.range u ≃ Set.range v := Equiv.subtypeEquivRight fun x ↦ by rw [hrange]
  let σ := ((Equiv.ofInjective u hu).trans changeRange).trans (Equiv.ofInjective v v.injective).symm
  refine ⟨v, σ, v.strictMono, ?_⟩
  funext i
  exact (Equiv.apply_ofInjective_symm v.injective (changeRange (Equiv.ofInjective u hu i))).symm

/-- Sorting all columns preserves their sums and changes the flag minor
product by a scalar sign. -/
theorem exists_sorted_columnFilling {R : Type*} [CommRing R] (h : μ.colLen 0 ≤ n)
    (C : FlagColumnFilling n μ) (hcol : ∀ j, Function.Injective (C j)) :
    ∃ D : FlagColumnFilling n μ, (∀ j, StrictMono (D j)) ∧ (∀ j, columnFillingSum D j = columnFillingSum C j) ∧
      ∃ t : R, columnFillingFlagProduct R h C = t • columnFillingFlagProduct R h D := by
  choose D σ hD hperm using fun j ↦ exists_increasing_comp_perm (C j) (hcol j)
  refine ⟨D, hD, fun j ↦ ?_, ∏ j, ((↑(Equiv.Perm.sign (σ j)) : ℤ) : R), ?_⟩
  · simp only [columnFillingSum, hperm j, Function.comp_apply]
    exact (Equiv.sum_comp (σ j) (fun i ↦ (D j i).val)).symm
  · simp only [columnFillingFlagProduct]
    simp_rw [hperm, flagPrefixMinor_comp_perm]
    exact Finset.prod_smul _ _ _

end QtSelection.LR.Horn
