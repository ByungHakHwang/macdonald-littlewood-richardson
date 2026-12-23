import QtSelection.LR.Horn.Spectra.SchubertPieriInitialSupport
import QtSelection.LR.Horn.Spectra.SchubertPieriTailHead
import QtSelection.LR.Horn.Spectra.SchubertChevalleyFiber

/-!
# The actual four-flag fibre at the first Pieri position

The fourth frame can realize any coordinate complement of the prescribed
row dimension in the second frame. At that choice, the actual four-flag
conditions agree with the initial relative Pieri branches.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev Vec (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ

private theorem injective_pieriInitialFrameRead (F : Square n) (hF : F.det ≠ 0) :
    Function.Injective ((pieriReverseRead n).comp F.mulVecLin) := by
  intro x y h
  apply Matrix.mulVec_injective_of_det_ne_zero hF
  funext i
  simpa only [LinearMap.comp_apply, pieriReverseRead_apply, Fin.rev_rev, Matrix.mulVecLin_apply]
    using congrFun h i.rev

private theorem map_pieriInitialFrameRead_inf_ne_bot_iff (F : Square n) (hF : F.det ≠ 0)
    (W L : Submodule ℂ (Vec n)) :
    (W.map F.mulVecLin).map (pieriReverseRead n) ⊓ L ≠ ⊥ ↔
      W ⊓ L.comap ((pieriReverseRead n).comp F.mulVecLin) ≠ ⊥ := by
  let T := (pieriReverseRead n).comp F.mulVecLin
  have hT : Function.Injective T := injective_pieriInitialFrameRead F hF
  rw [← Submodule.map_comp, Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨u,⟨⟨v,hv,rfl⟩,hL⟩,hNe⟩
    exact ⟨v,⟨hv,hL⟩,fun h ↦ hNe (by rw [h,map_zero])⟩
  · rintro ⟨v,⟨hW,hL⟩,hNe⟩
    exact ⟨T v,⟨⟨v,hW,rfl⟩,hL⟩,fun h ↦ hNe (hT (h.trans T.map_zero.symm))⟩

/-- The relative points of the first specialized row incidence over
a decreasing original pivot word. -/
def PieriInitialBranchSupport (a : Fin p → Fin n) (O : Finset (Fin n))
    (W : Submodule ℂ (Vec n)) : Prop :=
  let α := fun i ↦ (a i).val
  let F := pieriTail ℂ n
  let M := flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ
  ∃ j : Fin p, PieriInterlacing α (pieriIncrement α j) ∧
    FirstPieriChange α (pieriIncrement α j) j ∧
    (∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ F (pieriIncrement α j i))) ∧
    (W ⊓ F (α j+1)) ⊓ M ≠ ⊥

/-- The actual four-flag incidence separates into the two retained
head conditions and the first relative Pieri branch support. -/
theorem quadrupleIncidence_iff_initialPieriBranches (hp : p ≤ n) (hp₀ : 0 < p)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (x : Frames 3 n) (G : Square n) (hG : G.det ≠ 0)
    (hF : (parameterFrameMatrix x 1).det ≠ 0)
    (a : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B))
    (O : Finset (Fin n))
    (hSpec : (coordinateHead n (n-p+1-d)).comap G.mulVecLin =
      (flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ).comap
        ((pieriReverseRead n).comp (parameterFrameMatrix x 1).mulVecLin))
    (W : Submodule ℂ (Vec n)) (hW : Module.finrank ℂ W = p) :
    let K := schubertQuadrupleHeadIndices hp A B R C
    let X := (W.map (parameterFrameMatrix x 1).mulVecLin).map (pieriReverseRead n)
    (∀ j k, k ≤ n → (K j ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
      ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix (insertThirdIncidenceFrame x G) j).mulVecLin)) ↔
      (∀ k ≤ n, (K 0 ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
        ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix x 0).mulVecLin)) ∧
      (∀ k ≤ n, (K 3 ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
        ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix x 2).mulVecLin)) ∧
      PieriInitialBranchSupport a O X := by
  dsimp only
  let F := parameterFrameMatrix x 1
  let X := (W.map F.mulVecLin).map (pieriReverseRead n)
  let M := flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ
  let K := schubertQuadrupleHeadIndices hp A B R C
  have hX : Module.finrank ℂ X = p := by
    change Module.finrank ℂ ((W.map F.mulVecLin).map (pieriReverseRead n)) = p
    rw [← Submodule.map_comp, ← (Submodule.equivMapOfInjective _
      (injective_pieriInitialFrameRead F hF) W).finrank_eq]
    exact hW
  have hTail :
      (∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(X ⊓ pieriTail ℂ n (a i).val)) ↔
      ∀ k ≤ n, (K 1 ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
        ↥(W ⊓ (coordinateHead n k).comap F.mulVecLin) := by
    rw [show K 1 = schubertLabelSlots hp (schubertLabelDual hp B) from rfl, ← hSlots]
    exact pieriTailBounds_iff_headFrameBounds a ha W F hF
  have hRow :
      (∀ k ≤ n, (K 2 ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
        ↥(W ⊓ (coordinateHead n k).comap G.mulVecLin)) ↔ X ⊓ M ≠ ⊥ := by
    rw [show K 2 = schubertLabelSlots hp (schubertLabelDual hp R) from rfl,
      rowHeadIncidence_iff hp hp₀ R hR W hW G hG, hSpec]
    exact (map_pieriInitialFrameRead_inf_ne_bot_iff F hF W M).symm
  have hBranch := pieri_coordinate_initial_incidence_iff_successors hp₀ a ha O X hX
  constructor
  · intro h
    refine ⟨fun k hk ↦ h 0 k hk, fun k hk ↦ h 3 k hk, hBranch.mp ⟨?_,?_⟩⟩
    · exact hTail.mpr (fun k hk ↦ h 1 k hk)
    · exact hRow.mp (fun k hk ↦ h 2 k hk)
  · rintro ⟨h0,h3,hBr⟩ j k hk
    obtain ⟨h1,h2⟩ := hBranch.mpr hBr
    fin_cases j
    · exact h0 k hk
    · exact hTail.mp h1 k hk
    · exact hRow.mpr h2 k hk
    · exact h3 k hk

end QtSelection.LR.Horn
