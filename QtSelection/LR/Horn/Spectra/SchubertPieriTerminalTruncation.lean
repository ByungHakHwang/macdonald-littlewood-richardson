import QtSelection.LR.Horn.Spectra.SchubertPieriTerminalHeadGauge
import QtSelection.LR.Horn.Spectra.SchubertChevalleyParameterChart

/-!
# The truncated tail of a normalized Pieri branch

At an arbitrary first changed index, the terminal pencil lies in the
tail spanned exactly by the initial normalized columns. This truncates
only the row equation while retaining the full-rank plane chart.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The initial columns through the first changed index, inclusive. -/
def pieriTerminalPrefix (j : Fin p) : Fin (j.val+1) → Fin p :=
  Fin.castLE (Nat.succ_le_of_lt j.isLt)

theorem injective_pieriTerminalPrefix (j : Fin p) : Function.Injective (pieriTerminalPrefix j) := by
  intro i k h
  exact Fin.ext (congrArg (fun x : Fin p ↦ x.val) h)

@[simp] theorem pieriTerminalPrefix_last (j : Fin p) : pieriTerminalPrefix j (Fin.last j.val) = j :=
  Fin.ext rfl

theorem mem_range_pieriTerminalPrefix_iff (j i : Fin p) :
    i ∈ Set.range (pieriTerminalPrefix j) ↔ i ≤ j := by
  constructor
  · rintro ⟨k,rfl⟩
    exact Fin.le_def.mpr (Nat.le_of_lt_succ k.isLt)
  · intro h
    exact ⟨⟨i.val,Nat.lt_succ_of_le h⟩,Fin.ext rfl⟩

private theorem mulVec_pieriTerminalPrefix (j : Fin p) (A : Matrix (Fin n) (Fin p) ℂ) (v : Fin p → ℂ)
    (hv : ∀ i, j < i → v i = 0) :
    A.submatrix id (pieriTerminalPrefix j) *ᵥ (v ∘ pieriTerminalPrefix j) = A *ᵥ v := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  calc
    _ = ∑ i ∈ Finset.univ.image (pieriTerminalPrefix j), A r i * v i :=
      (Finset.sum_image (f := fun i : Fin p ↦ A r i * v i)
        (injective_pieriTerminalPrefix j).injOn).symm
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hji : j < i := lt_of_not_ge fun h ↦ hi (Finset.mem_image.mpr
        (let ⟨k,hk⟩ := (mem_range_pieriTerminalPrefix_iff j i).mpr h
         ⟨k,Finset.mem_univ _,hk⟩))
      rw [hv i hji, mul_zero]

/-- The last relevant tail of the full plane is the range of the
truncated columns, with no regularity assumption beyond the unchanged
later pivots. -/
theorem pieriReverseRange_inf_tail_eq_prefixRange
    (b : Fin p → Fin n) (hb : StrictAnti b) (j : Fin p)
    (t : Fin p → Fin n) (ht : ∀ i, j < i → t i = (b i).rev)
    (A : Matrix (Fin n) (Fin p) ℂ) (hNorm : A.submatrix t id = 1)
    (hSupp : ∀ i r, (b i).rev < r → A r i = 0) :
    A.mulVecLin.range.map (pieriReverseRead n) ⊓ pieriTail ℂ n (b j).val =
      (A.submatrix id (pieriTerminalPrefix j)).mulVecLin.range.map (pieriReverseRead n) := by
  let k := pieriTerminalPrefix j
  let N := A.submatrix id k
  have hN (v : Fin (j.val+1) → ℂ) :
      pieriReverseRead n (N *ᵥ v) ∈ pieriTail ℂ n (b j).val := by
    have hAnti : StrictAnti (b ∘ k) :=
      hb.comp_strictMono (fun _ _ h ↦ h)
    have hS (i : Fin (j.val+1)) (r : Fin n) : ((b ∘ k) i).rev < r → N r i = 0 :=
      hSupp (k i) r
    have h := reversed_mulVec_mem_pieriTail_of_column_support (b ∘ k) hAnti
      (Fin.last j.val) rfl N hS v
    simpa only [Function.comp_apply, k, pieriTerminalPrefix_last] using h
  ext x
  constructor
  · rintro ⟨⟨y,⟨v,hy⟩,rfl⟩,hx⟩
    change A *ᵥ v = y at hy
    subst y
    have hv (i : Fin p) (hi : j < i) : v i = 0 := by
      have hz := (mem_pieriTail ℂ).mp hx (b i) (hb hi)
      rw [pieriReverseRead_apply, ← ht i hi] at hz
      exact (normalized_matrix_mulVec_read t A hNorm v i).symm.trans hz
    refine ⟨N *ᵥ (v ∘ k),⟨v ∘ k,rfl⟩,?_⟩
    rw [mulVec_pieriTerminalPrefix j A v hv]
  · rintro ⟨y,⟨v,hy⟩,rfl⟩
    change N *ᵥ v = y at hy
    subst y
    let w (i : Fin p) := if hi : i.val < j.val+1 then v ⟨i.val,hi⟩ else 0
    have hW : w ∘ k = v := by
      funext i
      simp only [w, Function.comp_apply, k, pieriTerminalPrefix, Fin.val_castLE, dite_eq_left i.isLt]
    have hZero (i : Fin p) (hi : j < i) : w i = 0 := by
      exact dite_eq_right (Nat.not_lt.mpr (Nat.succ_le_of_lt hi))
    have hEq := mulVec_pieriTerminalPrefix j A w hZero
    change N *ᵥ (w ∘ k) = _ at hEq
    rw [hW] at hEq
    exact ⟨⟨A *ᵥ w,⟨w,rfl⟩,congrArg (pieriReverseRead n) hEq.symm⟩, hN v⟩

theorem coordinatePieriSection_le_tail (S : Finset (Fin n)) (a l : ℕ) (u : ℂ) :
    coordinatePieriSection S (pieriCoordinateCut S a) l u ≤ pieriTail ℂ n a := by
  rintro _ ⟨v,hv,rfl⟩
  have hTail : v ∈ (pieriTail ℂ S.card (pieriCoordinateCut S a)).comap (pieriCoordinateFrame S).toLinearMap := hv.1
  rw [← comap_pieriTail_eq_restricted_coordinate_cut] at hTail
  exact hTail

/-- Restricting normalized columns to an initial segment preserves
normalization at the corresponding initial pivot rows. -/
theorem submatrix_pieriTerminalPrefix_normalized (t : Fin p → Fin n) (j : Fin p)
    (A : Matrix (Fin n) (Fin p) ℂ) (hA : A.submatrix t id = 1) :
    (A.submatrix id (pieriTerminalPrefix j)).submatrix (t ∘ pieriTerminalPrefix j) id = 1 := by
  apply Matrix.ext
  intro i k
  have h := congrFun (congrFun hA (pieriTerminalPrefix j i)) (pieriTerminalPrefix j k)
  change A (t (pieriTerminalPrefix j i)) (pieriTerminalPrefix j k) = _ at h ⊢
  simpa only [Matrix.one_apply, (injective_pieriTerminalPrefix j).eq_iff] using h

end QtSelection.LR.Horn
