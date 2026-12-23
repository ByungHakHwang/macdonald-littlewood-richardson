import QtSelection.LR.Horn.Spectra.SchubertChevalleyRelativeCut
import QtSelection.LR.Horn.Spectra.SchubertChevalleyExactSpecialization

/-!
# The enumerative Schubert projection formula for one box

In the special fibre, each exact one-box cover has an invertible local
chart for the four-frame projection. Compact conservation then gives
the one-box projection formula for the actual intersection numbers.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private theorem pi_dual_iff_rectangle (hp : p ≤ n) (A : SchubertLabel n p) :
    pi (schubertLabelSlots hp (schubertLabelDual hp A)) = rectangularComplement p (n-p) A.val := by
  rw [schubertLabelSlots_dual, pi_map_rev_eq_tau, tau_eq_rectangularComplement_pi, pi_schubertLabelSlots]
  simp [Finset.card_compl]

private theorem adjacentPivot_nonempty_of_oneBoxCover (hp : p ≤ n) (B : SchubertLabel n p) (M : SchubertOneBoxCover B) :
    Nonempty (SchubertAdjacentPivot (schubertLabelSlots hp (schubertLabelDual hp M.val))
      (schubertLabelSlots hp (schubertLabelDual hp B)) p) := by
  let S := schubertLabelSlots hp (schubertLabelDual hp B)
  let T := schubertLabelSlots hp (schubertLabelDual hp M.val)
  have hS : S.card = p := card_schubertLabelSlots _ _
  have hT : T.card = p := card_schubertLabelSlots _ _
  have hLe : pi T ≤ pi S := by
    rw [show pi T = _ from pi_dual_iff_rectangle hp M.val, show pi S = _ from pi_dual_iff_rectangle hp B]
    intro a ha
    obtain ⟨hi, hj, hCell⟩ := (mem_rectangularComplement M.val.val).mp ha
    exact (mem_rectangularComplement B.val).mpr ⟨hi, hj, fun h ↦ hCell (M.property.1 h)⟩
  have hOne : (pi T).card + 1 = (pi S).card := by
    change (pi (schubertLabelSlots hp (schubertLabelDual hp M.val))).card + 1 =
      (pi (schubertLabelSlots hp (schubertLabelDual hp B))).card
    rw [pi_schubertLabelSlots, pi_schubertLabelSlots]
    have hB := card_schubertLabel_add_dual hp B
    have hM := card_schubertLabel_add_dual hp M.val
    have hCard := M.property.2
    omega
  obtain ⟨i, hi, hj, hSep⟩ := exists_single_pivot_change_of_pi_card_add_one hS hT hLe hOne
  exact ⟨⟨hT,hS,i,hi,hj,hSep⟩⟩

/-- The one-box Schubert projection formula for actual complex
Grassmannian intersection numbers. -/
theorem schubertRowProjection_one [Fintype (SchubertLabel n p)]
    (hp : p ≤ n) (hp₀ : 0 < p) (hq : p < n) (A B R C : SchubertLabel n p) (hR : R.val = rowShape 1)
    (hD : C.val.card = A.val.card + B.val.card + R.val.card) :
    headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
      (card_schubertQuadrupleHeadIndices hp A B R C) hp
      (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD) =
      ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C := by
  apply schubertRowProjection_one_of_chevalleyExactRegularLocal hp hp₀ hq A B R C hR hD
  intro x hDet _ hDeriv hExact G hG hSpec L z hz
  let y := insertThirdIncidenceFrame x G
  let S₀ := terminalSchubertReference n p
  let S := schubertLabelSlots hp (schubertLabelDual hp B)
  have hzWeak : (z.val.1,y) ∈ headFlagIncidenceSet L p := by
    have h := z.property
    change (z.val.1,z.val.2) ∈ headFlagIncidenceSet L p at h
    rw [hz] at h
    exact h
  let Z := headFlagIncidenceFiberEquiv L p y ⟨z.val.1, hzWeak⟩
  let E := chevalleySpecialFiberEquiv hp hp₀ A B R C hR x G (hDet 1) hG hSpec (fun M W ↦ (hExact M W).2 1)
  let w := E.symm Z
  let M := w.1
  let W := w.2
  let K := schubertTripleHeadIndices hp A M.val C
  have hW : W.val = grassmannianCoordinatePlane z.val.1 := by
    have h := congrArg (fun u : HeadFlagIncidenceFiber L p y ↦ u.val) (E.apply_symm_apply Z)
    exact h
  obtain ⟨d⟩ := adjacentPivot_nonempty_of_oneBoxCover hp B M
  have hInv : ∀ j, (parameterFrameMatrix z.val.2 j).det ≠ 0 := by
    rw [hz]
    intro j
    fin_cases j
    · exact hDet 0
    · exact hDet 1
    · exact hG
    · exact hDet 2
  have hCentral : (coordinateHead n (n-p)).comap (parameterFrameMatrix z.val.2 2).mulVecLin =
      (flagCoordinateSubspace Sᶜ).comap (parameterFrameMatrix z.val.2 1).mulVecLin := by
    rw [hz, parameterFrameMatrix_insertThird_two, parameterFrameMatrix_insertThird_one]
    exact hSpec
  have hPos0 : flagPosition (grassmannianCoordinatePlane z.val.1) (coordinateHead n) = S₀ :=
    hW ▸ (hExact M W).1
  have hPos (j : Fin 3) : flagPosition ((grassmannianCoordinatePlane z.val.1).map
      (parameterFrameMatrix (chevalleyDropRowFrame z.val.2) j).mulVecLin) (coordinateHead n) = K j := by
    rw [← hW, hz, chevalleyDropRowFrame_insertThird]
    exact (hExact M W).2 j
  apply exists_openPartialHomeomorph_chevalleyRelativeCut S₀ K d (card_terminalSchubertReference hp)
    (card_schubertTripleHeadIndices hp A M.val C) L hp hp₀ R hR rfl rfl rfl rfl rfl z hInv hCentral
    hPos0 hPos
  intro u hu
  rw [hz, chevalleyDropRowFrame_insertThird] at hu
  exact hDeriv M u hu

end QtSelection.LR.Horn
