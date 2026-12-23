import QtSelection.LR.Horn.Spectra.SchubertPieriStageIncidenceTopology
import QtSelection.LR.Horn.Spectra.SchubertPieriMultiFrameChart

/-!
# The hard pivot chart of the moving Pieri incidence

A normalized hard-pivot chart maps to the same open subspace of the
full intermediate incidence used for adjacent children. It allows all
pivot gaps between the deeper hard position and the parent.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

variable (S₀ : Finset (Fin n)) (K L : Fin 3 → Finset (Fin n))
  (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)

private abbrev s := fun i ↦ (b i).rev
private abbrev Multi := SchubertPieriMultiFrameIncidence S₀ K (1 : Fin 3) (s b)

/-- The actual moving plane and scalar in the normalized hard pivot chart. -/
abbrev SchubertPieriHardStageNormalizedIncidence :=
  {w : Multi S₀ K b × ℂ //
    (((grassmannianCoordinatePlane w.1.val.1).map (parameterFrameMatrix w.1.val.2 1).mulVecLin).map
      (pieriReverseRead n)) ⊓ coordinatePieriSection ((Finset.univ.image a) ∪ O)ᶜ
        (pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val) l w.2 ≠ ⊥}

variable (hRef : S₀ = terminalSchubertReference n p) (h0 : L 0 = K 0)
  (h1 : L 1 = Finset.univ.image (s b)) (h2 : L 2 = K 2)

private def hardToStageOpen (u : SchubertPieriHardStageNormalizedIncidence S₀ K a b j O l) :
    SchubertPieriStageOpen L (K 1) a b j O l := by
  let z := u.val.1
  let W := grassmannianCoordinatePlane z.val.1
  have hInv := z.property.1
  have h₀ : flagPosition (W.map (parameterFrameMatrix z.val.2 0).mulVecLin) (coordinateHead n) = L 0 :=
    (z.property.2.2.1 0 (by decide)).trans h0.symm
  have h₂ : flagPosition (W.map (parameterFrameMatrix z.val.2 2).mulVecLin) (coordinateHead n) = L 2 :=
    (z.property.2.2.1 2 (by decide)).trans h2.symm
  have hInc : z.val ∈ headFlagIncidenceSet L p := by
    intro i k hk
    fin_cases i
    · exact schubertPieriStageExactHead_of_position _ (hInv 0) W _ h₀ k hk
    · change (L 1 ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
        ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix z.val.2 1).mulVecLin)
      rw [h1,finrank_inf_comap_frame_of_det _ (hInv 1)]
      exact z.property.2.2.2.1 k hk
    · exact schubertPieriStageExactHead_of_position _ (hInv 2) W _ h₂ k hk
  exact ⟨⟨(z.val.1,(z.val.2,u.val.2)),hInc,u.property⟩,hInv,z.property.2.1.trans hRef,h₀,h₂,z.property.2.2.2.2⟩

private def hardFromStageOpen (u : SchubertPieriStageOpen L (K 1) a b j O l) :
    SchubertPieriHardStageNormalizedIncidence S₀ K a b j O l := by
  let z := u.val.val
  let W := grassmannianCoordinatePlane z.1
  have hInv : ∀ i, (parameterFrameMatrix z.2.1 i).det ≠ 0 := u.property.1
  have hOut (i : Fin 3) (hi : i ≠ 1) : flagPosition (W.map (parameterFrameMatrix z.2.1 i).mulVecLin)
      (coordinateHead n) = K i := by
    fin_cases i
    · exact u.property.2.2.1.trans h0
    · exact (hi rfl).elim
    · exact u.property.2.2.2.1.trans h2
  have hMid : CoordinateHeadSchubertIncidence (Finset.univ.image (s b)) (W.map (parameterFrameMatrix z.2.1 1).mulVecLin) := by
    intro k hk
    rw [← h1, ← finrank_inf_comap_frame_of_det _ (hInv 1)]
    exact u.val.property.1 1 k hk
  exact ⟨(⟨(z.1,z.2.1),hInv,u.property.2.1.trans hRef.symm,hOut,hMid,u.property.2.2.2.2⟩,z.2.2),u.val.property.2⟩

/-- The hard normalized incidence is homeomorphic to an open part of
the full moving stage. -/
def schubertPieriHardStageOpenHomeomorph :
    SchubertPieriHardStageNormalizedIncidence S₀ K a b j O l ≃ₜ
      SchubertPieriStageOpen L (K 1) a b j O l := by
  let f := hardToStageOpen S₀ K L a b j O l hRef h0 h1 h2
  let g := hardFromStageOpen S₀ K L a b j O l hRef h0 h1 h2
  have hF : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hA : Continuous (fun z : SchubertPieriHardStageNormalizedIncidence S₀ K a b j O l ↦ z.val.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    exact (continuous_fst.comp hA).prodMk ((continuous_snd.comp hA).prodMk
      (continuous_snd.comp continuous_subtype_val))
  have hG : Continuous g := by
    apply Continuous.subtype_mk
    have hX : Continuous (fun z : SchubertPieriStageOpen L (K 1) a b j O l ↦ z.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (((continuous_fst.comp hX).prodMk ((continuous_fst.comp continuous_snd).comp hX)).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_snd).comp hX)
  exact ⟨⟨f,g,fun _ ↦ rfl,fun _ ↦ rfl⟩,hF,hG⟩

theorem schubertPieriHardStageOpenHomeomorph_apply_val
    (u : SchubertPieriHardStageNormalizedIncidence S₀ K a b j O l) :
    (schubertPieriHardStageOpenHomeomorph S₀ K L a b j O l hRef h0 h1 h2 u).val.val =
      (u.val.1.val.1,(u.val.1.val.2,u.val.2)) := rfl

end QtSelection.LR.Horn
