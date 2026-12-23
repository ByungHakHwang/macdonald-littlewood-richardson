import QtSelection.LR.Horn.Spectra.SchubertChevalleyBoundary
import QtSelection.LR.Horn.Spectra.SchubertCoordinateIncidenceFrame
import QtSelection.LR.Horn.Spectra.SchubertRowProjection

/-!
# The special four-flag fibre for a one-box input

The row step is set to the complement of the pivots of the second input.
The four-flag fibre is then the disjoint union of the triple fibres with
one box appended to that input, provided their second positions are exact.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev FrameTuple (m n : ℕ) := Fin m × Fin n × Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Plane (n : ℕ) := Submodule ℂ (Fin n → ℂ)

/-- Insert an additional inverse frame in position two, keeping the other
three matrices fixed. -/
def insertThirdIncidenceFrame (x : FrameTuple 3 n) (G : Square n) : FrameTuple 4 n :=
  fun (j, i, k) ↦ (![parameterFrameMatrix x 0, parameterFrameMatrix x 1, G, parameterFrameMatrix x 2] :
    Fin 4 → Square n) j i k

@[simp] theorem parameterFrameMatrix_insertThird_zero (x : FrameTuple 3 n) (G : Square n) :
    parameterFrameMatrix (insertThirdIncidenceFrame x G) 0 = parameterFrameMatrix x 0 := rfl

@[simp] theorem parameterFrameMatrix_insertThird_one (x : FrameTuple 3 n) (G : Square n) :
    parameterFrameMatrix (insertThirdIncidenceFrame x G) 1 = parameterFrameMatrix x 1 := rfl

@[simp] theorem parameterFrameMatrix_insertThird_two (x : FrameTuple 3 n) (G : Square n) :
    parameterFrameMatrix (insertThirdIncidenceFrame x G) 2 = G := rfl

@[simp] theorem parameterFrameMatrix_insertThird_three (x : FrameTuple 3 n) (G : Square n) :
    parameterFrameMatrix (insertThirdIncidenceFrame x G) 3 = parameterFrameMatrix x 2 := rfl

/-- The labels obtained from `B` by adding one box inside the rectangle. -/
abbrev SchubertOneBoxCover (B : SchubertLabel n p) :=
  {M : SchubertLabel n p // B.val ≤ M.val ∧ M.val.card = B.val.card + 1}

private theorem schubertLabelDual_val (hp : p ≤ n) (A : SchubertLabel n p) :
    (schubertLabelDual hp A).val = rectangularComplement p (n-p) A.val := by
  rw [← pi_schubertLabelSlots hp (schubertLabelDual hp A), schubertLabelSlots_dual,
    pi_map_rev_eq_tau, tau_eq_rectangularComplement_pi, pi_schubertLabelSlots]
  simp [Finset.card_compl]

private theorem schubertLabelDual_anti (hp : p ≤ n) {A B : SchubertLabel n p} (h : A.val ≤ B.val) :
    (schubertLabelDual hp B).val ≤ (schubertLabelDual hp A).val := by
  rw [schubertLabelDual_val hp A, schubertLabelDual_val hp B]
  rintro ⟨i,j⟩ hij
  obtain ⟨hi, hj, hCell⟩ := (mem_rectangularComplement B.val).mp hij
  exact (mem_rectangularComplement A.val).mpr ⟨hi, hj, fun hc ↦ hCell (h hc)⟩

private theorem schubertLabelDual_anti_iff (hp : p ≤ n) {A B : SchubertLabel n p} :
    (schubertLabelDual hp B).val ≤ (schubertLabelDual hp A).val ↔ A.val ≤ B.val := by
  refine ⟨fun h ↦ ?_, schubertLabelDual_anti hp⟩
  simpa only [schubertLabelDual_dual] using schubertLabelDual_anti hp h

private theorem oneBoxCover_iff_head (hp : p ≤ n) (B M : SchubertLabel n p) :
    (B.val ≤ M.val ∧ M.val.card = B.val.card+1) ↔
      pi (schubertLabelSlots hp (schubertLabelDual hp M)) ≤ pi (schubertLabelSlots hp (schubertLabelDual hp B)) ∧
      (pi (schubertLabelSlots hp (schubertLabelDual hp M))).card+1 =
        (pi (schubertLabelSlots hp (schubertLabelDual hp B))).card := by
  simp only [pi_schubertLabelSlots, schubertLabelDual_anti_iff]
  have hB := card_schubertLabel_add_dual hp B
  have hM := card_schubertLabel_add_dual hp M
  apply and_congr_right
  intro _
  omega

private theorem schubertLabelDualSlots_injective (hp : p ≤ n) :
    Function.Injective (fun A : SchubertLabel n p ↦ schubertLabelSlots hp (schubertLabelDual hp A)) := by
  intro A B he
  have hv : (schubertLabelDual hp A).val = (schubertLabelDual hp B).val := by
    simpa only [pi_schubertLabelSlots] using congrArg pi he
  have him := congrArg (schubertLabelDual hp) (Subtype.ext hv)
  simpa only [schubertLabelDual_dual] using him

private theorem coe_oneBoxCover_exists_of_head (hp : p ≤ n) (B : SchubertLabel n p)
    {U : Finset (Fin n)} (hU : U.card = p)
    (hLe : pi U ≤ pi (schubertLabelSlots hp (schubertLabelDual hp B)))
    (hD : (pi U).card+1 = (pi (schubertLabelSlots hp (schubertLabelDual hp B))).card) :
    ∃ M : SchubertOneBoxCover B, U = schubertLabelSlots hp (schubertLabelDual hp M.val) := by
  let A : SchubertLabel n p := piRectangleEquiv hp ⟨U, hU⟩
  let M := schubertLabelDual hp A
  have hSlot : schubertLabelSlots hp (schubertLabelDual hp M) = U := by
    change schubertLabelSlots hp (schubertLabelDual hp (schubertLabelDual hp A)) = U
    rw [schubertLabelDual_dual]
    change (((piRectangleEquiv hp).symm ((piRectangleEquiv hp) ⟨U, hU⟩)).val) = U
    rw [Equiv.symm_apply_apply]
  exact ⟨⟨M, (oneBoxCover_iff_head hp B M).mpr (hSlot.symm ▸ ⟨hLe, hD⟩)⟩, hSlot.symm⟩

private theorem head_condition_iff (F : Square n) (hF : F.det ≠ 0) (S : Finset (Fin n)) (W : Plane n) :
    (∀ k ≤ n, (S ∩ spectralPrefix n k).card ≤ Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap F.mulVecLin)) ↔
      CoordinateHeadSchubertIncidence S (W.map F.mulVecLin) := by
  simp only [CoordinateHeadSchubertIncidence, finrank_inf_comap_frame_of_det F hF]

private theorem finrank_map_frame (F : Square n) (hF : F.det ≠ 0) (W : Plane n) :
    Module.finrank ℂ (W.map F.mulVecLin) = Module.finrank ℂ W :=
  (Submodule.equivMapOfInjective _ (Matrix.mulVec_injective_of_det_ne_zero hF) W).finrank_eq.symm

/-- A one-box row condition can be specialized to the complement of the
second flag pivots, while the other inverse frames are kept fixed. -/
theorem exists_chevalleySpecialFrame (hp : p ≤ n) (B : SchubertLabel n p) (F : Square n) (hF : F.det ≠ 0) :
    ∃ G : Square n, G.det ≠ 0 ∧ (coordinateHead n (n-p)).comap G.mulVecLin =
      (flagCoordinateSubspace (schubertLabelSlots hp (schubertLabelDual hp B))ᶜ).comap F.mulVecLin := by
  have hCard : (schubertLabelSlots hp (schubertLabelDual hp B))ᶜ.card = n-p := by
    simp [Finset.card_compl]
  simpa only [hCard] using exists_coordinateHead_comap_eq (schubertLabelSlots hp (schubertLabelDual hp B))ᶜ F hF

private theorem quadrupleIncidence_iff_exists_cover (hp : p ≤ n) (hp₀ : 0 < p)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape 1) (x : FrameTuple 3 n) (G : Square n)
    (hF : (parameterFrameMatrix x 1).det ≠ 0) (hG : G.det ≠ 0)
    (hSpecial : (coordinateHead n (n-p)).comap G.mulVecLin =
      (flagCoordinateSubspace (schubertLabelSlots hp (schubertLabelDual hp B))ᶜ).comap (parameterFrameMatrix x 1).mulVecLin)
    (W : Plane n) (hW : Module.finrank ℂ W = p) :
    (∀ j k, k ≤ n → (schubertQuadrupleHeadIndices hp A B R C j ∩ spectralPrefix n k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap
        (parameterFrameMatrix (insertThirdIncidenceFrame x G) j).mulVecLin)) ↔
    ∃ M : SchubertOneBoxCover B, ∀ j k, k ≤ n →
      (schubertTripleHeadIndices hp A M.val C j ∩ spectralPrefix n k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix x j).mulVecLin) := by
  let F := parameterFrameMatrix x 1
  let V := W.map F.mulVecLin
  let S := schubertLabelSlots hp (schubertLabelDual hp B)
  have hV : Module.finrank ℂ V = p := (finrank_map_frame F hF W).trans hW
  have hRow : (∀ k ≤ n, (schubertLabelSlots hp (schubertLabelDual hp R) ∩ spectralPrefix n k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap G.mulVecLin)) ↔ V ⊓ flagCoordinateSubspace Sᶜ ≠ ⊥ := by
    rw [rowHeadIncidence_iff hp hp₀ R hR W hW G hG]
    have hDim : n-p+1-1 = n-p := by omega
    rw [hDim, hSpecial]
    apply not_congr
    rw [← Submodule.finrank_eq_zero, finrank_inf_comap_frame_of_det F hF, Submodule.finrank_eq_zero]
  constructor
  · intro h
    have hB := (head_condition_iff F hF S W).mp (h 1)
    have hMeet := hRow.mp (h 2)
    obtain ⟨U, hU, hLe, hD, hInc⟩ :=
      (coordinateHeadSchubertIncidence_meets_compl_iff_exists_cover S V (card_schubertLabelSlots hp _) hV hB).mp hMeet
    obtain ⟨M, hM⟩ := coe_oneBoxCover_exists_of_head hp B hU hLe hD
    refine ⟨M, fun j => ?_⟩
    fin_cases j
    · exact h 0
    · have hMInc : CoordinateHeadSchubertIncidence (schubertLabelSlots hp (schubertLabelDual hp M.val)) V := by
        simpa only [hM] using hInc
      exact (head_condition_iff F hF (schubertLabelSlots hp (schubertLabelDual hp M.val)) W).mpr hMInc
    · exact h 3
  · rintro ⟨M, hM⟩
    let U := schubertLabelSlots hp (schubertLabelDual hp M.val)
    have hCover := (oneBoxCover_iff_head hp B M.val).mp M.property
    have hInc := (head_condition_iff F hF U W).mp (hM 1)
    have hPi := (coordinateHeadSchubertIncidence_iff_pi_le U V ((card_schubertLabelSlots hp _).trans hV.symm)).mp hInc
    have hB := (coordinateHeadSchubertIncidence_iff_pi_le S V ((card_schubertLabelSlots hp _).trans hV.symm)).mpr
      (hPi.trans hCover.1)
    have hMeet := (coordinateHeadSchubertIncidence_meets_compl_iff_exists_cover S V
      (card_schubertLabelSlots hp _) hV hB).mpr ⟨U, card_schubertLabelSlots hp _, hCover.1, hCover.2, hInc⟩
    intro j
    fin_cases j
    · exact hM 0
    · exact (head_condition_iff F hF S W).mpr hB
    · exact hRow.mpr hMeet
    · exact hM 2

/-- The special fibre splits as the disjoint union of the triple fibres
indexed by the one-box covers. Exactness of their second flag positions
ensures that no plane occurs twice. -/
def chevalleySpecialFiberEquiv (hp : p ≤ n) (hp₀ : 0 < p) (A B R C : SchubertLabel n p)
    (hR : R.val = rowShape 1) (x : FrameTuple 3 n) (G : Square n)
    (hF : (parameterFrameMatrix x 1).det ≠ 0) (hG : G.det ≠ 0)
    (hSpecial : (coordinateHead n (n-p)).comap G.mulVecLin =
      (flagCoordinateSubspace (schubertLabelSlots hp (schubertLabelDual hp B))ᶜ).comap (parameterFrameMatrix x 1).mulVecLin)
    (hExact : ∀ (M : SchubertOneBoxCover B) (W : HeadFlagIncidenceFiber (schubertTripleHeadIndices hp A M.val C) p x),
      flagPosition (W.val.map (parameterFrameMatrix x 1).mulVecLin) (coordinateHead n) =
        schubertLabelSlots hp (schubertLabelDual hp M.val)) :
    (Σ M : SchubertOneBoxCover B, HeadFlagIncidenceFiber (schubertTripleHeadIndices hp A M.val C) p x) ≃
      HeadFlagIncidenceFiber (schubertQuadrupleHeadIndices hp A B R C) p (insertThirdIncidenceFrame x G) := by
  let X := (Σ M : SchubertOneBoxCover B, HeadFlagIncidenceFiber (schubertTripleHeadIndices hp A M.val C) p x)
  let Y := HeadFlagIncidenceFiber (schubertQuadrupleHeadIndices hp A B R C) p (insertThirdIncidenceFrame x G)
  let hIff (W : Plane n) (hW : Module.finrank ℂ W = p) :=
    quadrupleIncidence_iff_exists_cover hp hp₀ A B R C hR x G hF hG hSpecial W hW
  let f (w : X) : Y := ⟨w.2.val, w.2.property.1, (hIff _ w.2.property.1).mpr ⟨w.1, w.2.property.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨M, W⟩ ⟨N, V⟩ hEq
    have hWV : W.val = V.val := congrArg Subtype.val hEq
    have hMN : M = N := Subtype.ext (schubertLabelDualSlots_injective hp ((hExact M W).symm.trans (hWV ▸ hExact N V)))
    subst N
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hWV))
  · intro W
    obtain ⟨M, hM⟩ := (hIff _ W.property.1).mp W.property.2
    exact ⟨⟨M, ⟨W.val, W.property.1, hM⟩⟩, Subtype.ext rfl⟩

end QtSelection.LR.Horn
