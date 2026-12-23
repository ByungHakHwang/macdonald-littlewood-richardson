import QtSelection.LR.Horn.Spectra.CyclicFlagFullWeight

/-!
# The frame vectors and head coefficient of a diagram flag

A diagram flag gives a vector for each frame. Its upper triangular
right character is the partition, and the head functional has the
same character under the opposite triangular left action.
-/

noncomputable section

open scoped Matrix InnerProductSpace

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev r (i : Fin (n+1)) := i.val+1
private abbrev hr (i : Fin (n+1)) : r i ≤ n+1 := Nat.succ_le_of_lt i.isLt
private abbrev gaps (D : YoungDiagram) (i : Fin (n+1)) : ℕ := D.rowLen i - D.rowLen (i.val+1)

/-- The repeated prefix-minor vector of the given diagram and frame. -/
abbrev diagramFlagFrameVector (D : YoungDiagram) (hD : D.colLen 0 ≤ n+1) (X : Frame n) :
    diagramFlagSpace D hD :=
  cyclicFlagVector hr (gaps D) X

/-- Left multiplication on frames is the diagram flag representation. -/
theorem diagramFlagFrameVector_left (D : YoungDiagram) (hD : D.colLen 0 ≤ n+1) (G X : Frame n) :
    diagramFlagRepresentation D hD G (diagramFlagFrameVector D hD X) =
      diagramFlagFrameVector D hD (G*X) :=
  Subtype.ext (pluckerTensorRepresentation_cyclicPluckerFlagVector hr (gaps D) G X)

private theorem fullPrefixCharacter_eq_weight (D : YoungDiagram) (hD : D.colLen 0 ≤ n+1) (U : Frame n) :
    flagPrefixCharacter hr (gaps D) (fun _ ↦ U) = ∏ i : Fin (n+1), U i i ^ D.rowLen i := by
  let a (i : Fin (n+1)) := D.rowLen i
  have ha : Antitone a := fun _ _ hij ↦ D.rowLen_anti _ _ hij
  have hGap : gaps D = fullFlagGapCount a := by
    funext i
    have hShape := YoungDiagram.ofRowLensFin_rowLen D hD
    have h := fullFlagGapCount_eq_rowGap a ha i
    rw [show YoungDiagram.ofRowLensFin a ha = D from hShape] at h
    exact h.symm
  rw [hGap, ← flagTensorHead_fullFlagGapCount a ha (fun i ↦ U i i)]
  simp only [flagPrefixCharacter, flagTensorDiagonalWeight, Fintype.prod_sigma,
    pluckerHeadCoordinate, pluckerHeadRowSet_orderEmb]
  exact Finset.prod_congr rfl fun i _ ↦ (Fin.prod_const _ _).symm

/-- Upper triangular multiplication on the right scales a frame
vector by the row character of the diagram. -/
theorem diagramFlagFrameVector_right (D : YoungDiagram) (hD : D.colLen 0 ≤ n+1) (X U : Frame n)
    (hU : U.IsUpperTriangular) :
    diagramFlagFrameVector D hD (X*U) = (∏ i : Fin (n+1), U i i ^ D.rowLen i) • diagramFlagFrameVector D hD X := by
  have h := flagPrefixTensor_mul_right hr (gaps D) (fun _ ↦ X) (fun _ ↦ U) (fun _ ↦ hU)
  rw [fullPrefixCharacter_eq_weight D hD U] at h
  apply Subtype.ext
  exact congrArg (WithLp.toLp 2) h

/-- The distinguished head coefficient extracts the standard flag coordinate. -/
def diagramFlagHeadEval (D : YoungDiagram) (hD : D.colLen 0 ≤ n+1) :
    diagramFlagSpace D hD →ₗ[ℂ] ℂ :=
  (LinearMap.proj (pluckerHeadCoordinate hr (gaps D))).comp
    ((WithLp.linearEquiv 2 ℂ (PluckerTensorIndex (Fin (n+1)) r (gaps D) → ℂ)).toLinearMap.comp
      (diagramFlagSpace D hD).subtype)

@[simp] theorem diagramFlagHeadEval_identity (D : YoungDiagram) (hD : D.colLen 0 ≤ n+1) :
    diagramFlagHeadEval D hD (diagramFlagFrameVector D hD (1 : Frame n)) = 1 := by
  change flagPrefixTensor hr (gaps D) (fun _ ↦ (1 : Frame n)) (pluckerHeadCoordinate hr (gaps D)) = 1
  rw [flagPrefixTensor_identity, ite_eq_left rfl]

private theorem diagramFlagHeadEval_eq_inner (D : YoungDiagram) (hD : D.colLen 0 ≤ n+1)
    (v : diagramFlagSpace D hD) :
    diagramFlagHeadEval D hD v = ⟪diagramFlagFrameVector D hD (1 : Frame n),v⟫_ℂ := by
  classical
  change v.val (pluckerHeadCoordinate hr (gaps D)) =
    ⟪(diagramFlagFrameVector D hD (1 : Frame n)).val,v.val⟫_ℂ
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change _ = ∑ p, v.val p * star (flagPrefixTensor hr (gaps D) (fun _ ↦ (1 : Frame n)) p)
  simp only [flagPrefixTensor_identity, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- On a lower triangular matrix, the head coefficient has the
diagram's row character. -/
theorem diagramFlagHeadEval_lower (D : YoungDiagram) (hD : D.colLen 0 ≤ n+1) (G : Frame n)
    (hG : G.IsLowerTriangular) (v : diagramFlagSpace D hD) :
    diagramFlagHeadEval D hD (diagramFlagRepresentation D hD G v) =
      (∏ i : Fin (n+1), G i i ^ D.rowLen i) * diagramFlagHeadEval D hD v := by
  have hUpper : Gᴴ.IsUpperTriangular := by
    intro i j hij
    simp [Matrix.conjTranspose_apply, hG hij]
  have h := diagramFlagFrameVector_left D hD Gᴴ 1
  rw [Matrix.mul_one] at h
  have hR := diagramFlagFrameVector_right D hD 1 Gᴴ hUpper
  rw [Matrix.one_mul] at hR
  rw [hR] at h
  let w := diagramFlagFrameVector D hD (1 : Frame n)
  let z := ∏ i : Fin (n+1), (Gᴴ) i i ^ D.rowLen i
  calc
    _ = ⟪diagramFlagRepresentation D hD Gᴴ w,v⟫_ℂ :=
      (diagramFlagHeadEval_eq_inner D hD _).trans (diagramFlagRepresentation_adjoint D hD G w v)
    _ = ⟪z • w,v⟫_ℂ := congrArg (fun u : diagramFlagSpace D hD ↦ ⟪u,v⟫_ℂ) h
    _ = star z * ⟪w,v⟫_ℂ := inner_smul_left w v z
    _ = _ := by
      rw [show ⟪w,v⟫_ℂ = diagramFlagHeadEval D hD v from (diagramFlagHeadEval_eq_inner D hD v).symm]
      apply congrArg (fun c : ℂ ↦ c * diagramFlagHeadEval D hD v)
      change (starRingEnd ℂ) (∏ i : Fin (n+1), (Gᴴ) i i ^ D.rowLen i) = _
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [map_pow]
      exact congrArg (fun x : ℂ ↦ x ^ D.rowLen i) (star_star (G i i))

end QtSelection.LR.Horn
