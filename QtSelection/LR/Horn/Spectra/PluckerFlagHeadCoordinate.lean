import QtSelection.LR.Horn.Spectra.PluckerFlagDiagonal

/-!
# The distinguished head coordinate of a flag tensor

Among all choices of row subsets the consecutive initial subsets
uniquely minimize the total sum of their row positions. This is the
coordinate of the flag tensor at the identity matrix.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] {n : ℕ} {r N : ι → ℕ}

/-- The set of the first `r` rows. -/
def pluckerHeadRowSet {r : ℕ} (h : r ≤ n) : Set.powersetCard (Fin n) r :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono (Fin.castLE h) (fun _ _ hlt ↦ hlt))

@[simp] theorem pluckerHeadRowSet_orderEmb {r : ℕ} (h : r ≤ n) (i : Fin r) :
    Set.powersetCard.ofFinEmbEquiv.symm (pluckerHeadRowSet h) i = Fin.castLE h i := by
  let e := OrderEmbedding.ofStrictMono (Fin.castLE h) (fun _ _ hlt ↦ hlt)
  have he : Set.powersetCard.ofFinEmbEquiv.symm (pluckerHeadRowSet h) = e :=
    Set.powersetCard.ofFinEmbEquiv.symm_apply_apply e
  rw [he]
  rfl

/-- The tuple of initial row subsets for all repeated prefix factors. -/
def pluckerHeadCoordinate (h : ∀ s, r s ≤ n) (N : ι → ℕ) : PluckerTensorIndex (Fin n) r N :=
  fun p ↦ pluckerHeadRowSet (h p.1)

/-- Additive cost of a tensor coordinate, used to separate the head
from every other coordinate by a single positive diagonal. -/
def flagTensorRowCost (x : PluckerTensorIndex (Fin n) r N) : ℕ :=
  ∑ p : Σ s, Fin (N s), ∑ i : Fin (r p.1), (Set.powersetCard.ofFinEmbEquiv.symm (x p) i).val

private theorem val_le_orderEmb {k : ℕ} (e : Fin k ↪o Fin n) (i : Fin k) : i.val ≤ (e i).val := by
  have h : ∀ (j : ℕ) (hj : j < k), j ≤ (e ⟨j,hj⟩).val := by
    intro j
    induction j with
    | zero => exact fun hj ↦ Nat.zero_le (e ⟨0,hj⟩).val
    | succ j ih =>
      intro hj
      have hj' : j < k := (Nat.lt_succ_self j).trans hj
      have he : (e ⟨j,hj'⟩).val < (e ⟨j+1,hj⟩).val := e.strictMono (Nat.lt_succ_self j)
      have hI := ih hj'
      omega
  exact h i.val i.isLt

/-- The standard flag coordinate is the unique minimizer of the row
position sum. -/
theorem flagTensorRowCost_head_lt (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    {x : PluckerTensorIndex (Fin n) r N} (hx : x ≠ pluckerHeadCoordinate h N) :
    flagTensorRowCost (pluckerHeadCoordinate h N) < flagTensorRowCost x := by
  classical
  let y := pluckerHeadCoordinate h N
  have hLE (p : Σ s, Fin (N s)) (i : Fin (r p.1)) :
      (Set.powersetCard.ofFinEmbEquiv.symm (y p) i).val ≤
        (Set.powersetCard.ofFinEmbEquiv.symm (x p) i).val := by
    change (Set.powersetCard.ofFinEmbEquiv.symm (pluckerHeadRowSet (h p.1)) i).val ≤ _
    rw [pluckerHeadRowSet_orderEmb]
    exact val_le_orderEmb _ i
  obtain ⟨p,hp⟩ : ∃ p, x p ≠ y p := by
    by_contra! hp
    exact hx (funext hp)
  obtain ⟨i,hi⟩ : ∃ i, Set.powersetCard.ofFinEmbEquiv.symm (x p) i ≠
      Set.powersetCard.ofFinEmbEquiv.symm (y p) i := by
    by_contra! hsame
    apply hp
    apply Set.powersetCard.ofFinEmbEquiv.symm.injective
    ext j
    exact congrArg Fin.val (hsame j)
  have hlt : (Set.powersetCard.ofFinEmbEquiv.symm (y p) i).val <
      (Set.powersetCard.ofFinEmbEquiv.symm (x p) i).val := lt_of_le_of_ne (hLE p i) (fun hEq ↦ hi (Fin.ext hEq.symm))
  apply Finset.sum_lt_sum (fun q _ ↦ Finset.sum_le_sum (fun k _ ↦ hLE q k))
  refine ⟨p,Finset.mem_univ _,?_⟩
  exact Finset.sum_lt_sum (fun k _ ↦ hLE p k) ⟨i,Finset.mem_univ _,hlt⟩

/-- The tensor at the identity is precisely the standard coordinate
vector. -/
theorem flagPrefixTensor_identity (h : ∀ s, r s ≤ n) (N : ι → ℕ) (x : PluckerTensorIndex (Fin n) r N) :
    flagPrefixTensor h N (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ)) x =
      if x = pluckerHeadCoordinate h N then 1 else 0 := by
  classical
  let y := pluckerHeadCoordinate h N
  have hMinor (p : Σ s, Fin (N s)) :
      ((flagPrefixFrame (h p.1) (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix
        (Set.powersetCard.ofFinEmbEquiv.symm (x p)) id).det = if x p = y p then 1 else 0 := by
    have he := congrArg (fun M : Matrix (Set.powersetCard (Fin n) (r p.1)) _ ℂ ↦ M (x p) (y p))
      (pluckerCompoundMatrix_one (r p.1) (m := Fin n))
    rw [Matrix.one_apply] at he
    change ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix (Set.powersetCard.ofFinEmbEquiv.symm (x p))
      (Set.powersetCard.ofFinEmbEquiv.symm (y p))).det = _ at he
    have hCols : (Set.powersetCard.ofFinEmbEquiv.symm (y p) : Fin (r p.1) → Fin n) = Fin.castLE (h p.1) :=
      funext (pluckerHeadRowSet_orderEmb (h p.1))
    rw [hCols] at he
    exact he
  unfold flagPrefixTensor pluckerTensorCoordinate
  simp only [hMinor]
  by_cases he : x = y
  · simp [he,y]
  have hp : ∃ p, x p ≠ y p := by
    by_contra! hp
    exact he (funext hp)
  obtain ⟨p,hp⟩ := hp
  rw [show (if x = pluckerHeadCoordinate h N then (1 : ℂ) else 0) = 0 from ite_eq_right he]
  exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)

end QtSelection.LR.Horn
