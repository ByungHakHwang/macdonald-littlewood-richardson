import QtSelection.LR.Horn.Spectra.SchubertHeadIncidenceTopology
import QtSelection.LR.Horn.Spectra.SchubertGrassmannianPivotChart
import QtSelection.LR.Horn.Spectra.SchubertFrameStrictDerivative

/-!
# Open conditions for the local one-box incidence chart

An exact position for any one invertible frame is open inside its weak
incidence. The chart may also impose the terminal reference position
and pivot normalization in one distinguished frame.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ} {ρ : Type*}

private abbrev FrameTuple (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n → ℂ

theorem continuous_parameterFrameMatrix (j : ρ) : Continuous (fun x : FrameTuple ρ n ↦ parameterFrameMatrix x j) :=
  continuous_matrix fun i k ↦ continuous_apply (j,i,k)

theorem isOpen_invertible_parameterFrames [Finite ρ] :
    IsOpen {x : FrameTuple ρ n | ∀ j, (parameterFrameMatrix x j).det ≠ 0} := by
  have he : {x : FrameTuple ρ n | ∀ j, (parameterFrameMatrix x j).det ≠ 0} =
      ⋂ j : ρ, {x : FrameTuple ρ n | (parameterFrameMatrix x j).det ≠ 0} := by ext x; simp
  rw [he]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_ne.preimage (continuous_parameterFrameMatrix j).matrix_det

/-- Exact position at a selected invertible frame is relatively open in
the weak incidence, independently of the positions of the other frames. -/
theorem isOpen_exactHeadFlagIncidenceAt (K : ρ → Finset (Fin n)) (p : ℕ) (j : ρ) :
    IsOpen {w : headFlagIncidenceSet K p | (parameterFrameMatrix w.val.2 j).det ≠ 0 ∧
      flagPosition ((grassmannianCoordinatePlane w.val.1).map (parameterFrameMatrix w.val.2 j).mulVecLin)
        (coordinateHead n) = K j} := by
  have hD : IsOpen {w : headFlagIncidenceSet K p | (parameterFrameMatrix w.val.2 j).det ≠ 0} :=
    isOpen_ne.preimage ((continuous_parameterFrameMatrix j).comp (continuous_snd.comp continuous_subtype_val)).matrix_det
  let U (a : Fin (n+1)) : Set (headFlagIncidenceSet K p) :=
    {w | Module.finrank ℂ ↥(grassmannianCoordinatePlane w.val.1 ⊓
      (coordinateHead n a.val).comap (parameterFrameMatrix w.val.2 j).mulVecLin) ≤ (K j ∩ spectralPrefix n a.val).card}
  have hU : IsOpen (⋂ a, U a) := isOpen_iInter_of_finite fun a ↦
    (isOpen_finrank_inf_coordinateFlag_comap_le (spectralPrefix n a.val) (fun x ↦ parameterFrameMatrix x j)
      (continuous_parameterFrameMatrix j) _ p).preimage continuous_subtype_val
  convert hD.inter hU using 1
  ext w
  simp only [mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, U]
  refine and_congr_right (fun hDet ↦ ?_)
  let W := grassmannianCoordinatePlane w.val.1
  let F := parameterFrameMatrix w.val.2 j
  let I := flagPosition (n := n) (W.map F.mulVecLin) (coordinateHead n)
  have hRank (a : ℕ) (ha : a ≤ n) : Module.finrank ℂ ↥(W ⊓ (coordinateHead n a).comap F.mulVecLin) =
      (I ∩ spectralPrefix n a).card := by
    rw [finrank_inf_comap_frame_of_det F hDet, finrank_inf_eq_card_flagPosition_prefix _ _
      (monotone_coordinateHead n) finrank_coordinateHead a ha]
  constructor
  · intro he a
    change Module.finrank ℂ ↥(W ⊓ (coordinateHead n a.val).comap F.mulVecLin) ≤ _
    rw [hRank a.val (Nat.le_of_lt_succ a.isLt), show I = K j from he]
  · intro h
    apply eq_of_all_prefix_cards_eq
    intro a ha
    refine le_antisymm ?_ ?_
    · exact (hRank a ha).symm.le.trans (h ⟨a, Nat.lt_succ_of_le ha⟩)
    · exact (w.property j a ha).trans (hRank a ha).le

/-- Open chart around an exact one-box branch in four-flag incidence. -/
def chevalleyRelativeOpen (K : Fin 4 → Finset (Fin n)) (T : Finset (Fin n)) (p : ℕ) :
    Set (headFlagIncidenceSet K p) :=
  {z | (∀ j, (parameterFrameMatrix z.val.2 j).det ≠ 0) ∧
    flagPosition (grassmannianCoordinatePlane z.val.1) (coordinateHead n) = terminalSchubertReference n p ∧
    flagPosition ((grassmannianCoordinatePlane z.val.1).map (parameterFrameMatrix z.val.2 0).mulVecLin)
      (coordinateHead n) = K 0 ∧
    flagPosition ((grassmannianCoordinatePlane z.val.1).map (parameterFrameMatrix z.val.2 3).mulVecLin)
      (coordinateHead n) = K 3 ∧
    GrassmannianPivotOpen T z.val.1 (parameterFrameMatrix z.val.2 1)}

theorem isOpen_chevalleyRelativeOpen (K : Fin 4 → Finset (Fin n)) (T : Finset (Fin n)) (hp : p ≤ n) :
    IsOpen (chevalleyRelativeOpen K T p) := by
  have hW : Continuous (fun z : headFlagIncidenceSet K p ↦ z.val.1) := continuous_fst.comp continuous_subtype_val
  have hF : Continuous (fun z : headFlagIncidenceSet K p ↦ z.val.2) := continuous_snd.comp continuous_subtype_val
  have hD := (isOpen_invertible_parameterFrames (n := n) (ρ := Fin 4)).preimage hF
  have hS := (isOpen_terminalCoordinatePosition n p hp).preimage hW
  have h₀ := isOpen_exactHeadFlagIncidenceAt K p 0
  have h₃ := isOpen_exactHeadFlagIncidenceAt K p 3
  have hT := (isOpen_grassmannianPivotOpen (r := p) T).preimage (hW.prodMk ((continuous_parameterFrameMatrix 1).comp hF))
  convert hD.inter (hS.inter (h₀.inter (h₃.inter hT))) using 1
  ext z
  simp only [chevalleyRelativeOpen, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, ⟨h.1 0, h.2.2.1⟩, ⟨h.1 3, h.2.2.2.1⟩, h.2.2.2.2⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1.2, h.2.2.2.1.2, h.2.2.2.2⟩⟩

end QtSelection.LR.Horn
