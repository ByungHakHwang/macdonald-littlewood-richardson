import QtSelection.LR.Horn.Spectra.SchubertLineInsertionFrame
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Inverse frames for the maximal-row Pieri condition

The maximal row specifies the first line of its inverse frame. If this
line is transverse to the last proper head step of a second frame, the
prepended flag is represented by a continuous choice of inverse matrix.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Square (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev Vectors (n : ℕ) := Fin (n+1) → ℂ

/-- A generator of the first line of an invertible inverse frame. -/
def inverseFrameFirstVector (G : Square n) : Vectors n := G⁻¹ *ᵥ (Pi.single 0 1)

/-- The proper head hyperplane of `B` is transverse to the first line of
`G` exactly when this coordinate is nonzero. -/
def frameFirstLineLastCoordinate (B G : Square n) : ℂ :=
  (B *ᵥ inverseFrameFirstVector G) (Fin.last n)

private def prependLineForwardMatrix (v : Vectors n) : Square n :=
  LinearMap.toMatrix' ((replaceLastCoordinate v).comp
    (LinearEquiv.funCongrLeft ℂ ℂ (finRotate (n+1))).toLinearMap)

private theorem prependLineForwardMatrix_mulVecLin (v : Vectors n) (hv : v (Fin.last n) ≠ 0) :
    (prependLineForwardMatrix v).mulVecLin = (prependCoordinateLineFrame v hv).toLinearMap :=
  Matrix.toLin'_toMatrix' _

private theorem isUnit_prependLineForwardMatrix (v : Vectors n) (hv : v (Fin.last n) ≠ 0) :
    IsUnit (prependLineForwardMatrix v).det := by
  have hInj : Function.Injective (prependLineForwardMatrix v).mulVecLin := by
    rw [prependLineForwardMatrix_mulVecLin v hv]
    exact (prependCoordinateLineFrame v hv).injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)

private theorem coordinateHead_one_eq_span_single : coordinateHead (n+1) 1 =
    Submodule.span ℂ ({Pi.single (0 : Fin (n+1)) (1 : ℂ)} : Set (Vectors n)) := by
  have hSet : spectralPrefix (n+1) 1 = {0} := by
    ext i
    simp only [mem_spectralPrefix, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
    omega
  rw [coordinateHead, hSet, flagCoordinateSubspace_eq_span, Finset.coe_singleton, Set.image_singleton,
    Pi.basisFun_apply]

theorem coordinateHead_one_comap_eq_span_inverseFrameFirstVector (G : Square n) (hG : G.det ≠ 0) :
    (coordinateHead (n+1) 1).comap G.mulVecLin = Submodule.span ℂ ({inverseFrameFirstVector G} : Set (Vectors n)) := by
  let e := LinearEquiv.ofInjectiveEndo G.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hG)
  have hInv : G⁻¹.mulVecLin = e.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply e.injective
    change G.mulVecLin (G⁻¹.mulVecLin x) = e (e.symm x)
    rw [e.apply_symm_apply, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,
      Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG), Matrix.mulVecLin_one]
    rfl
  change (coordinateHead (n+1) 1).comap e.toLinearMap = _
  rw [Submodule.comap_equiv_eq_map_symm, ← hInv, coordinateHead_one_eq_span_single,
    Submodule.map_span, Set.image_singleton]
  rfl

theorem disjoint_firstLine_head_comap (B G : Square n) (hGood : frameFirstLineLastCoordinate B G ≠ 0)
    {k : ℕ} (hk : k ≤ n) : Disjoint (Submodule.span ℂ ({inverseFrameFirstVector G} : Set (Vectors n)))
      ((coordinateHead (n+1) k).comap B.mulVecLin) := by
  apply (Submodule.disjoint_span_singleton_of_notMem ?_).symm
  intro h
  apply hGood
  exact (mem_flagCoordinateSubspace _ _).mp h (Fin.last n) (by simp [mem_spectralPrefix, not_lt_of_ge hk])

/-- The inverse frame whose first line is that of `G` and whose proper
later steps add that line to the successive head steps of `B`. -/
def prependMaxRowFrame (B G : Square n) : Square n :=
  (prependLineForwardMatrix (B *ᵥ inverseFrameFirstVector G))⁻¹ * B

theorem coordinateHead_comap_prependMaxRowFrame (B G : Square n) (hB : B.det ≠ 0)
    (hGood : frameFirstLineLastCoordinate B G ≠ 0) {k : ℕ} (hk : k ≤ n) :
    (coordinateHead (n+1) (k+1)).comap (prependMaxRowFrame B G).mulVecLin =
      Submodule.span ℂ ({inverseFrameFirstVector G} : Set (Vectors n)) ⊔
        (coordinateHead (n+1) k).comap B.mulVecLin := by
  let v := B *ᵥ inverseFrameFirstVector G
  let E := prependCoordinateLineFrame v hGood
  let M := prependLineForwardMatrix v
  have hUnit := isUnit_prependLineForwardMatrix v hGood
  have hInv : M⁻¹.mulVecLin = E.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply E.injective
    have hEval : E (M⁻¹.mulVecLin x) = M.mulVecLin (M⁻¹.mulVecLin x) := by
      rw [prependLineForwardMatrix_mulVecLin v hGood]
      rfl
    change E (M⁻¹.mulVecLin x) = E (E.symm x)
    rw [hEval, E.apply_symm_apply, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,
      Matrix.mul_nonsing_inv M hUnit, Matrix.mulVecLin_one]
    rfl
  change (coordinateHead (n+1) (k+1)).comap (M⁻¹ * B).mulVecLin = _
  rw [Matrix.mulVecLin_mul, Submodule.comap_comp, hInv, ← Submodule.map_equiv_eq_comap_symm,
    map_coordinateHead_prependCoordinateLineFrame v hGood hk]
  let U := LinearEquiv.ofInjectiveEndo B.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hB)
  change (Submodule.span ℂ {v} ⊔ coordinateHead (n+1) k).comap U.toLinearMap = _
  rw [Submodule.comap_equiv_eq_map_symm, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
    ← Submodule.comap_equiv_eq_map_symm]
  have he : U.symm v = inverseFrameFirstVector G := U.symm_apply_apply _
  change Submodule.span ℂ {U.symm v} ⊔ (coordinateHead (n+1) k).comap B.mulVecLin = _
  rw [he]

private theorem continuousAt_inv_matrix (G : Square n) (hG : G.det ≠ 0) : ContinuousAt Inv.inv G := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hG

theorem continuousAt_inverseFrameFirstVector (G : Square n) (hG : G.det ≠ 0) :
    ContinuousAt inverseFrameFirstVector G := by
  let w : Vectors n := Pi.single (0 : Fin (n+1)) (1 : ℂ)
  have hc : Continuous (fun _ : Square n ↦ w) := continuous_const
  have hf : Continuous (fun B : Square n ↦ B *ᵥ w) := continuous_id.matrix_mulVec hc
  change ContinuousAt (fun B : Square n ↦ B⁻¹ *ᵥ w) G
  exact ContinuousAt.comp' (f := (Inv.inv : Square n → Square n)) (g := fun B ↦ B *ᵥ w)
    hf.continuousAt (continuousAt_inv_matrix G hG)

private theorem continuousAt_mulVec_first (B G : Square n) (hG : G.det ≠ 0) :
    ContinuousAt (fun z : Square n × Square n ↦ z.1 *ᵥ inverseFrameFirstVector z.2) (B,G) := by
  have hf : Continuous (fun z : Square n × Vectors n ↦ z.1 *ᵥ z.2) := continuous_fst.matrix_mulVec continuous_snd
  have hv : ContinuousAt (fun z : Square n × Square n ↦ inverseFrameFirstVector z.2) (B,G) :=
    ContinuousAt.comp (f := Prod.snd) (g := inverseFrameFirstVector)
      (continuousAt_inverseFrameFirstVector G hG) continuousAt_snd
  exact ContinuousAt.comp (f := fun z : Square n × Square n ↦ (z.1, inverseFrameFirstVector z.2))
    (g := fun z : Square n × Vectors n ↦ z.1 *ᵥ z.2) hf.continuousAt (continuousAt_fst.prodMk hv)

theorem continuousAt_frameFirstLineLastCoordinate (B G : Square n) (hG : G.det ≠ 0) :
    ContinuousAt (fun z : Square n × Square n ↦ frameFirstLineLastCoordinate z.1 z.2) (B,G) :=
  (continuous_apply (Fin.last n)).continuousAt.comp' (continuousAt_mulVec_first B G hG)

private theorem continuous_prependLineForwardMatrix : Continuous (prependLineForwardMatrix (n := n)) := by
  apply continuous_matrix
  intro i j
  let x : Vectors n := (LinearEquiv.funCongrLeft ℂ ℂ (finRotate (n+1))) (Pi.single j 1)
  change Continuous (fun v : Vectors n ↦ replaceLastCoordinate v x i)
  simp only [replaceLastCoordinate_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  exact continuous_const.add (continuous_const.mul ((continuous_apply i).sub continuous_const))

theorem continuousAt_prependMaxRowFrame (B G : Square n) (hG : G.det ≠ 0)
    (hGood : frameFirstLineLastCoordinate B G ≠ 0) :
    ContinuousAt (fun z : Square n × Square n ↦ prependMaxRowFrame z.1 z.2) (B,G) := by
  unfold prependMaxRowFrame
  have hP : ContinuousAt (fun z : Square n × Square n ↦ prependLineForwardMatrix (z.1 *ᵥ inverseFrameFirstVector z.2)) (B,G) :=
    continuous_prependLineForwardMatrix.continuousAt.comp' (continuousAt_mulVec_first B G hG)
  have hInv := continuousAt_inv_matrix (prependLineForwardMatrix (B *ᵥ inverseFrameFirstVector G))
    (isUnit_prependLineForwardMatrix _ hGood).ne_zero
  have hInvP : ContinuousAt (fun z : Square n × Square n ↦
      (prependLineForwardMatrix (z.1 *ᵥ inverseFrameFirstVector z.2))⁻¹) (B,G) :=
    ContinuousAt.comp' (f := fun z : Square n × Square n ↦ prependLineForwardMatrix (z.1 *ᵥ inverseFrameFirstVector z.2))
      (g := (Inv.inv : Square n → Square n)) hInv hP
  exact hInvP.mul continuousAt_fst

/-- Every invertible target frame is a prepended frame at a transverse
pair. This supplies a point over each principal open of triple frames. -/
theorem exists_prependMaxRowFrame_eq (G : Square n) (hG : G.det ≠ 0) :
    ∃ B : Square n, B.det ≠ 0 ∧ frameFirstLineLastCoordinate B G ≠ 0 ∧ prependMaxRowFrame B G = G := by
  let e := finRotate (n+1)
  let P : Square n := e.permMatrix ℂ
  have hP : IsUnit P := by
    have h := (Group.isUnit e⁻¹).map (Matrix.permMatrixHom (R := ℂ))
    simpa only [Matrix.permMatrixHom_apply, inv_inv] using h
  let B := P * G
  have hv : B *ᵥ inverseFrameFirstVector G = Pi.single (Fin.last n) 1 := by
    change (P * G) *ᵥ (G⁻¹ *ᵥ Pi.single 0 1) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_right G P (isUnit_iff_ne_zero.mpr hG),
      Matrix.permMatrix_mulVec]
    funext j
    have hj : e j = 0 ↔ j = Fin.last n := by
      rw [← show e (Fin.last n) = 0 from finRotate_last, e.apply_eq_iff_eq]
    simp [Function.comp_apply, Pi.single_apply, hj]
  have hF : prependLineForwardMatrix (Pi.single (Fin.last n) (1 : ℂ)) = P := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (prependLineForwardMatrix (Pi.single (Fin.last n) (1 : ℂ))).mulVecLin x = P.mulVecLin x
    rw [prependLineForwardMatrix_mulVecLin (Pi.single (Fin.last n) (1 : ℂ)) (by simp)]
    change replaceLastCoordinate (Pi.single (Fin.last n) 1) (x ∘ e) = P *ᵥ x
    rw [replaceLastCoordinate_apply, sub_self, smul_zero, add_zero, Matrix.permMatrix_mulVec]
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [show B = P * G from rfl, Matrix.det_mul]
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp hP).ne_zero hG
  · unfold frameFirstLineLastCoordinate
    rw [hv, Pi.single_eq_same]
    exact one_ne_zero
  · unfold prependMaxRowFrame
    rw [hv, hF, show B = P * G from rfl,
      Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)]

end QtSelection.LR.Horn
