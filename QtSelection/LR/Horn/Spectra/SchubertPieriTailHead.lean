import QtSelection.LR.Horn.Spectra.SchubertPieriAdjacentLabels
import QtSelection.LR.Horn.Spectra.SchubertPieriTerminalHeadGauge

/-!
# Tail words and head prefix conditions

The tail incidence bounds used in the Pieri pencil coincide with the
head prefix conditions used in the polynomial Schubert frame charts.
The transport respects the actual distinguished frame.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- Reversing coordinates maps the inclusive head at a reversed pivot to
the tail at the original pivot. -/
theorem coordinateHead_map_pieriReverseRead_eq_pieriTail (q : Fin n) :
    (coordinateHead n (q.rev.val+1)).map (pieriReverseRead n) = pieriTail ℂ n q.val := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    apply (mem_pieriTail ℂ).mpr
    intro i hi
    have h : q.rev < i.rev := Fin.rev_lt_rev.mpr hi
    rw [pieriReverseRead_apply]
    exact (mem_flagCoordinateSubspace _ _).mp hy i.rev (fun h' ↦
      (Nat.not_lt_of_ge (Nat.succ_le_of_lt h)) ((mem_spectralPrefix i.rev).mp h'))
  · intro hx
    let y := pieriReverseRead n x
    have hy : y ∈ coordinateHead n (q.rev.val+1) := by
      apply (mem_flagCoordinateSubspace _ _).mpr
      intro k hk
      have h : q.rev < k := Fin.lt_def.mpr (by
        have hz : ¬ k.val < q.rev.val+1 := fun he ↦ hk ((mem_spectralPrefix k).mpr he)
        omega)
      have h' : k.rev < q := by
        simpa only [Fin.rev_rev] using (Fin.rev_lt_rev.mpr h)
      rw [show y k = x k.rev from rfl]
      exact (mem_pieriTail ℂ).mp hx k.rev h'
    refine ⟨y,hy,?_⟩
    funext i
    change x i.rev.rev = x i
    rw [Fin.rev_rev]

private theorem finrank_inter_pieriReverseTail (W : Submodule ℂ (Fin n → ℂ)) (q : Fin n) :
    Module.finrank ℂ ↥(W.map (pieriReverseRead n) ⊓ pieriTail ℂ n q.val) =
      Module.finrank ℂ ↥(W ⊓ coordinateHead n (q.rev.val+1)) := by
  rw [← coordinateHead_map_pieriReverseRead_eq_pieriTail q, ← pieriReverseEquiv_toLinearMap,
    ← Submodule.map_inf _ (pieriReverseEquiv n).injective]
  exact (pieriReverseEquiv n).finrank_map_eq _

/-- The descending Pieri tail bounds are exactly the increasing head
prefix bounds of the reversed word. -/
theorem pieriTailBounds_iff_coordinateHeadSchubertIncidence (b : Fin p → Fin n) (hb : StrictAnti b)
    (W : Submodule ℂ (Fin n → ℂ)) :
    (∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(W.map (pieriReverseRead n) ⊓ pieriTail ℂ n (b i).val)) ↔
      CoordinateHeadSchubertIncidence (pieriWordHeadPositions b) W := by
  let a (i : Fin p) := (b i).rev
  have ha : StrictMono a := fun i j hij ↦ Fin.rev_lt_rev.mpr (hb hij)
  constructor
  · intro h k _
    have hg (i : Fin p) : i.val+1 ≤ Module.finrank ℂ
        ↥(W ⊓ (flagCoordinateSubspace (Finset.Iic (a i))).comap
          (1 : Matrix (Fin n) (Fin n) ℂ).mulVecLin) := by
      rw [Matrix.mulVecLin_one, Submodule.comap_id, ← coordinateHead_eq_Iic, ← finrank_inter_pieriReverseTail W (b i)]
      exact h i
    have hB := prefix_bound_of_headBounds ha (1 : Matrix (Fin n) (Fin n) ℂ) W hg k
    rw [Matrix.mulVecLin_one, Submodule.comap_id] at hB
    exact hB
  · intro h i
    let k := (a i).val+1
    have hk : k ≤ n := Nat.succ_le_of_lt (a i).isLt
    have hCard : ((Finset.univ.image a) ∩ spectralPrefix n k).card = i.val+1 := by
      rw [card_prefix_image a ha.injective]
      have he : (Finset.univ.filter fun j ↦ (a j).val < k) = Finset.Iic i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
        change (a j).val < (a i).val+1 ↔ j ≤ i
        rw [Nat.lt_succ_iff]
        exact ha.le_iff_le
      rw [he, Fin.card_Iic]
    specialize h k hk
    change ((Finset.univ.image a) ∩ spectralPrefix n k).card ≤ Module.finrank ℂ ↥(W ⊓ coordinateHead n k) at h
    rw [hCard] at h
    rw [finrank_inter_pieriReverseTail W (b i)]
    exact h

/-- In an invertible moving frame the tail bounds used by the
specialization are the actual head-frame incidence inequalities. -/
theorem pieriTailBounds_iff_headFrameBounds (b : Fin p → Fin n) (hb : StrictAnti b)
    (W : Submodule ℂ (Fin n → ℂ)) (F : Matrix (Fin n) (Fin n) ℂ) (hF : F.det ≠ 0) :
    (∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ
      ↥((W.map F.mulVecLin).map (pieriReverseRead n) ⊓ pieriTail ℂ n (b i).val)) ↔
      ∀ k ≤ n, (pieriWordHeadPositions b ∩ spectralPrefix n k).card ≤
        Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap F.mulVecLin) := by
  rw [pieriTailBounds_iff_coordinateHeadSchubertIncidence b hb]
  constructor
  · intro h k hk
    rw [finrank_inf_comap_frame_of_det F hF]
    exact h k hk
  · intro h k hk
    rw [← finrank_inf_comap_frame_of_det F hF]
    exact h k hk

end QtSelection.LR.Horn
