import QtSelection.LR.Horn.Spectra.SchubertMaxRowFrame
import QtSelection.LR.Horn.Spectra.SchubertMaxRowCombinatorics
import QtSelection.LR.Horn.Spectra.SchubertRowProjection

/-!
# Fibres of the maximal-row Pieri incidence

The maximal row requires containment of one transverse line. If the
second flag has the final pivot, prepending that line is exactly the
condition on the unique maximal-strip output. Otherwise the fibre is
empty.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (m n : ℕ) := Fin m × Fin (n+1) × Fin (n+1) → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev Plane (n : ℕ) := Submodule ℂ (Fin (n+1) → ℂ)

/-- Replace the second and row inverse frames by their prepended frame. -/
def prependMaxRowTripleFrames (x : Frames 4 n) : Frames 3 n :=
  fun (j, i, l) ↦ (![parameterFrameMatrix x 0,
    prependMaxRowFrame (parameterFrameMatrix x 1) (parameterFrameMatrix x 2), parameterFrameMatrix x 3] :
    Fin 3 → Square n) j i l

private theorem maxRowLine_finrank (B G : Square n) (hGood : frameFirstLineLastCoordinate B G ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ ({inverseFrameFirstVector G} : Set (Fin (n+1) → ℂ))) = 1 := by
  apply finrank_span_singleton
  intro h
  apply hGood
  simp [frameFirstLineLastCoordinate, h]

private theorem head_zero_comap_frame (B : Square n) (hB : B.det ≠ 0) :
    (coordinateHead (n+1) 0).comap B.mulVecLin = ⊥ := by
  have h0 : coordinateHead (n+1) 0 = ⊥ := Submodule.finrank_eq_zero.mp
    (finrank_coordinateHead 0 (Nat.zero_le _))
  rw [h0]
  exact LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_det_ne_zero hB)

private theorem head_top_comap_frame (B : Square n) : (coordinateHead (n+1) (n+1)).comap B.mulVecLin = ⊤ := by
  have hTop : coordinateHead (n+1) (n+1) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_coordinateHead _ le_rfl, Module.finrank_fin_fun])
  rw [hTop, Submodule.comap_top]

private theorem rowHead_max_iff (hp : p ≤ n+1) (hp₀ : 0 < p) (R : SchubertLabel (n+1) p)
    (hR : R.val = rowShape (n+1-p)) (W : Plane n) (hW : Module.finrank ℂ W = p)
    (B G : Square n) (hG : G.det ≠ 0) (hGood : frameFirstLineLastCoordinate B G ≠ 0) :
    (∀ k ≤ n+1, (schubertLabelSlots hp (schubertLabelDual hp R) ∩ spectralPrefix (n+1) k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead (n+1) k).comap G.mulVecLin)) ↔
    Submodule.span ℂ ({inverseFrameFirstVector G} : Set (Fin (n+1) → ℂ)) ≤ W := by
  let L := Submodule.span ℂ ({inverseFrameFirstVector G} : Set (Fin (n+1) → ℂ))
  have hL : Module.finrank ℂ L = 1 := maxRowLine_finrank B G hGood
  rw [rowHeadIncidence_iff hp hp₀ R hR W hW G hG]
  have he : n+1-p+1-(n+1-p) = 1 := by omega
  rw [he, coordinateHead_one_comap_eq_span_inverseFrameFirstVector G hG]
  constructor
  · intro h
    have hPos : 0 < Module.finrank ℂ ↥(W ⊓ L) := Nat.pos_of_ne_zero (fun hz ↦ h (Submodule.finrank_eq_zero.mp hz))
    have hEq : W ⊓ L = L := Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [hL]; omega)
    exact inf_eq_right.mp hEq
  · intro h
    rw [inf_eq_right.mpr h]
    intro h0
    have hZero : Module.finrank ℂ L = 0 := Submodule.finrank_eq_zero.mpr h0
    rw [hL] at hZero
    exact Nat.one_ne_zero hZero

private theorem maxRowHeadSlots_eq_prepend (hp : p ≤ n+1) (hp₀ : 0 < p)
    {B M : SchubertLabel (n+1) p} (hStrip : HorizontalStrip B.val M.val)
    (hDegree : M.val.card = B.val.card + (n+1-p)) :
    schubertLabelSlots hp (schubertLabelDual hp M) =
      prependLinePositions (schubertLabelSlots hp (schubertLabelDual hp B)) := by
  let I := schubertLabelSlots hp (schubertLabelDual hp B)
  let e := finRotate (n+1)
  have hLast : Fin.last n ∈ I := (last_mem_schubertLabelSlots_dual_iff hp hp₀ B).mpr
    ((horizontalStrip_maxRow_iff hp₀ B M).mp ⟨hStrip, hDegree⟩).1
  ext x
  rw [mem_schubertLabelSlots_dual_of_maxRow_iff hp hp₀ hStrip hDegree]
  change (x.val = 0 ∨ ∃ y ∈ I, y.val < n+1-1 ∧ x.val = y.val+1) ↔ x ∈ I.map e.toEmbedding
  constructor
  · rintro (h0 | ⟨y, hy, hlt, hv⟩)
    · have hx : x = e (Fin.last n) := Fin.ext (by rw [show e (Fin.last n) = 0 from finRotate_last]; exact h0)
      exact Finset.mem_map.mpr ⟨Fin.last n, hLast, hx.symm⟩
    · exact Finset.mem_map.mpr ⟨y, hy, Fin.ext ((congrArg Fin.val (finRotate_of_lt hlt)).trans hv.symm)⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
    by_cases hl : y = Fin.last n
    · left
      subst y
      change (e (Fin.last n)).val = 0
      simp only [show e (Fin.last n) = 0 from finRotate_last, Fin.val_zero]
    · right
      have hlt : y.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ y.isLt) (fun h ↦ hl (Fin.ext h))
      exact ⟨y, hy, hlt, congrArg Fin.val (finRotate_of_lt hlt)⟩

/-- At a transverse row line, the two conditions are exactly the single
head flag condition of the unique maximal-width Pieri output. -/
def maxRowFiberEquiv (hp : p ≤ n+1) (hp₀ : 0 < p) (A B R C M : SchubertLabel (n+1) p)
    (hR : R.val = rowShape (n+1-p)) (hStrip : HorizontalStrip B.val M.val)
    (hDegree : M.val.card = B.val.card + (n+1-p)) (x : Frames 4 n)
    (hB : (parameterFrameMatrix x 1).det ≠ 0) (hG : (parameterFrameMatrix x 2).det ≠ 0)
    (hGood : frameFirstLineLastCoordinate (parameterFrameMatrix x 1) (parameterFrameMatrix x 2) ≠ 0) :
    HeadFlagIncidenceFiber (schubertQuadrupleHeadIndices hp A B R C) p x ≃
      HeadFlagIncidenceFiber (schubertTripleHeadIndices hp A M C) p (prependMaxRowTripleFrames x) := by
  let F := parameterFrameMatrix x 1
  let G := parameterFrameMatrix x 2
  let P := prependMaxRowFrame F G
  let L := Submodule.span ℂ ({inverseFrameFirstVector G} : Set (Fin (n+1) → ℂ))
  let I := schubertLabelSlots hp (schubertLabelDual hp B)
  have hLast : Fin.last n ∈ I := (last_mem_schubertLabelSlots_dual_iff hp hp₀ B).mpr
    ((horizontalStrip_maxRow_iff hp₀ B M).mp ⟨hStrip, hDegree⟩).1
  apply Equiv.subtypeEquivRight
  intro W
  have hBRow (hW : Module.finrank ℂ W = p) := headFlagIncidence_prependLine_iff I hLast
    (card_schubertLabelSlots hp _) W L hW (maxRowLine_finrank F G hGood)
    (fun k ↦ (coordinateHead (n+1) k).comap F.mulVecLin) (fun k ↦ (coordinateHead (n+1) k).comap P.mulVecLin)
    (head_zero_comap_frame F hB) (head_top_comap_frame F) (fun k hk ↦ coordinateHead_comap_prependMaxRowFrame F G hB hGood hk)
    (fun k hk ↦ disjoint_firstLine_head_comap F G hGood hk)
  constructor
  · rintro ⟨hW, hWFlag⟩
    refine ⟨hW, fun j ↦ ?_⟩
    fin_cases j
    · exact hWFlag 0
    · have hJoint := (hBRow hW).mpr ⟨(rowHead_max_iff hp hp₀ R hR W hW F G hG hGood).mp (hWFlag 2), hWFlag 1⟩
      change ∀ k ≤ n+1, (schubertLabelSlots hp (schubertLabelDual hp M) ∩ spectralPrefix (n+1) k).card ≤
        Module.finrank ℂ ↥(W ⊓ (coordinateHead (n+1) k).comap P.mulVecLin)
      rw [maxRowHeadSlots_eq_prepend hp hp₀ hStrip hDegree]
      exact hJoint
    · exact hWFlag 3
  · rintro ⟨hW, hWFlag⟩
    have hJ : ∀ k ≤ n+1, (prependLinePositions I ∩ spectralPrefix (n+1) k).card ≤
        Module.finrank ℂ ↥(W ⊓ (coordinateHead (n+1) k).comap P.mulVecLin) := by
      have h := hWFlag 1
      change ∀ k ≤ n+1, (schubertLabelSlots hp (schubertLabelDual hp M) ∩ spectralPrefix (n+1) k).card ≤
        Module.finrank ℂ ↥(W ⊓ (coordinateHead (n+1) k).comap P.mulVecLin) at h
      rwa [maxRowHeadSlots_eq_prepend hp hp₀ hStrip hDegree] at h
    have hJoint := (hBRow hW).mp hJ
    refine ⟨hW, fun j ↦ ?_⟩
    fin_cases j
    · exact hWFlag 0
    · exact hJoint.2
    · exact (rowHead_max_iff hp hp₀ R hR W hW F G hG hGood).mpr hJoint.1
    · exact hWFlag 2

/-- A transverse maximal-row fibre is empty when the bottom input row
has positive length. -/
theorem isEmpty_maxRowFiber_of_bottom_pos (hp : p ≤ n+1) (hp₀ : 0 < p)
    (A B R C : SchubertLabel (n+1) p) (hR : R.val = rowShape (n+1-p))
    (hBottom : B.val.rowLen (p-1) ≠ 0) (x : Frames 4 n)
    (hG : (parameterFrameMatrix x 2).det ≠ 0)
    (hGood : frameFirstLineLastCoordinate (parameterFrameMatrix x 1) (parameterFrameMatrix x 2) ≠ 0) :
    IsEmpty (HeadFlagIncidenceFiber (schubertQuadrupleHeadIndices hp A B R C) p x) := by
  let F := parameterFrameMatrix x 1
  let G := parameterFrameMatrix x 2
  let I := schubertLabelSlots hp (schubertLabelDual hp B)
  let L := Submodule.span ℂ ({inverseFrameFirstVector G} : Set (Fin (n+1) → ℂ))
  refine ⟨fun W ↦ hBottom ((last_mem_schubertLabelSlots_dual_iff hp hp₀ B).mp ?_)⟩
  have hWL := (rowHead_max_iff hp hp₀ R hR W.val W.property.1 F G hG hGood).mp (W.property.2 2)
  exact last_mem_of_headFlagIncidence_of_transverse_line I (card_schubertLabelSlots hp _) W.val L
    ((coordinateHead (n+1) n).comap F.mulVecLin) W.property.1 (maxRowLine_finrank F G hGood) hWL
    (disjoint_firstLine_head_comap F G hGood le_rfl) (W.property.2 1 n (Nat.le_succ _))

end QtSelection.LR.Horn
