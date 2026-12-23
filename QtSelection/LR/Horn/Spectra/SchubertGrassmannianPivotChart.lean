import QtSelection.LR.Horn.Spectra.SchubertTopologicalCell

/-!
# Normalized pivot matrices on Grassmannian open charts

Invertibility of the pivot Gram operator describes an open chart, where
the normalized matrix is continuous and is determined by its range.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n r : ℕ}

/-- Open pivot condition for the image of a Grassmannian plane. -/
def GrassmannianPivotOpen (S : Finset (Fin n)) (W : GrassmannianSpace (Space n) r) (F : Square n) : Prop :=
  Function.Surjective (projectedPivotRead S W F)

theorem continuous_projectedPivotRead (S : Finset (Fin n)) :
    Continuous (fun x : GrassmannianSpace (Space n) r × Square n ↦ projectedPivotRead S x.1 x.2) :=
  continuous_const.clm_comp ((continuous_schubertEuclideanMatrix.comp continuous_snd).clm_comp
    (GrassmannianSpace.continuous_projector.comp continuous_fst))

theorem isOpen_grassmannianPivotOpen (S : Finset (Fin n)) :
    IsOpen {x : GrassmannianSpace (Space n) r × Square n | GrassmannianPivotOpen S x.1 x.2} := by
  let B (x : GrassmannianSpace (Space n) r × Square n) := projectedPivotRead S x.1 x.2
  let A (x : GrassmannianSpace (Space n) r × Square n) := (B x).comp (B x).adjoint
  have hA : Continuous A := (continuous_projectedPivotRead S).clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp (continuous_projectedPivotRead S))
  have hEq : {x : GrassmannianSpace (Space n) r × Square n | GrassmannianPivotOpen S x.1 x.2} =
      A ⁻¹' {T | IsUnit T} := by
    ext x
    change Function.Surjective (B x) ↔ IsUnit (A x)
    refine ⟨isUnit_comp_adjoint_of_surjective (B x), fun h y ↦ ?_⟩
    exact ⟨(B x).adjoint (Ring.inverse (A x) y), DFunLike.congr_fun (Ring.mul_inverse_cancel (A x) h) y⟩
  rw [hEq]
  exact Units.isOpen.preimage hA

/-- Coordinates of the normalized basis associated with a pivot chart. -/
def grassmannianPivotMatrix (S : Finset (Fin n)) (W : GrassmannianSpace (Space n) r) (F : Square n) :
    Matrix (Fin n) S ℂ := Matrix.toEuclideanLin.symm (normalizedPivotFrame S W F).toLinearMap

theorem grassmannianPivotMatrix_mulVec (S : Finset (Fin n)) (W : GrassmannianSpace (Space n) r) (F : Square n)
    (z : S → ℂ) : grassmannianPivotMatrix S W F *ᵥ z = (normalizedPivotFrame S W F (WithLp.toLp 2 z)).ofLp := by
  funext i
  have h := schubertEuclideanMatrix_apply (grassmannianPivotMatrix S W F) (WithLp.toLp 2 z) i
  rw [schubertEuclideanMatrix, grassmannianPivotMatrix, LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem grassmannianPivotMatrix_apply (S : Finset (Fin n)) (W : GrassmannianSpace (Space n) r) (F : Square n)
    (i : Fin n) (j : S) : grassmannianPivotMatrix S W F i j =
      (normalizedPivotFrame S W F (WithLp.toLp 2 (Pi.single j 1))).ofLp i := by
  have h := grassmannianPivotMatrix_mulVec S W F (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at h
  exact congrFun h i

theorem continuousAt_grassmannianPivotMatrix (S : Finset (Fin n))
    (W : GrassmannianSpace (Space n) r) (F : Square n) (h : GrassmannianPivotOpen S W F) :
    ContinuousAt (fun x : GrassmannianSpace (Space n) r × Square n ↦ grassmannianPivotMatrix S x.1 x.2) (W,F) := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [grassmannianPivotMatrix_apply]
  let hFrame := continuousAt_normalizedPivotFrame S W F h
  exact (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n ↦ ℂ) i).continuous.continuousAt.comp'
    (hFrame.clm_apply continuousAt_const)

theorem grassmannianPivotMatrix_normalized (S : Finset (Fin n))
    (W : GrassmannianSpace (Space n) r) (F : Square n) (h : GrassmannianPivotOpen S W F) :
    (grassmannianPivotMatrix S W F).submatrix (Subtype.val : S → Fin n) id = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.submatrix_apply, id_eq, grassmannianPivotMatrix_apply]
  have he := congrArg (fun u : EuclideanSpace ℂ S ↦ u i) (normalizedPivotFrame_restrict S W F h
    (WithLp.toLp 2 (Pi.single j 1)))
  rw [euclideanPivotRestriction_apply] at he
  exact he.trans (by simp [Pi.single_apply, Matrix.one_apply])

/-- A normalized matrix reads back its input at the pivot rows. -/
theorem normalized_matrix_mulVec_read {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → Fin n) (B : Matrix (Fin n) ι ℂ)
    (hNorm : B.submatrix t id = 1) (x : ι → ℂ) (i : ι) : (B *ᵥ x) (t i) = x i := by
  change ((B.submatrix t id) *ᵥ x) i = x i
  rw [hNorm, Matrix.one_mulVec]

/-- An orthogonal projection formula recovers the image plane on a
Grassmannian chart of matching pivot size. -/
theorem grassmannianPivotMatrix_range (S : Finset (Fin n)) (hS : S.card = r)
    (W : GrassmannianSpace (Space n) r) (F : Square n) (h : GrassmannianPivotOpen S W F) :
    (grassmannianPivotMatrix S W F).mulVecLin.range = (grassmannianCoordinatePlane W).map F.mulVecLin := by
  let B := grassmannianPivotMatrix S W F
  have hLe : B.mulVecLin.range ≤ (grassmannianCoordinatePlane W).map F.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change B *ᵥ x ∈ _
    rw [grassmannianPivotMatrix_mulVec]
    exact normalizedPivotFrame_mem S W F (WithLp.toLp 2 x)
  apply Submodule.eq_of_le_of_finrank_le hLe
  have hInj : Function.Injective B.mulVecLin := by
    intro x y hxy
    funext j
    have hRead := normalized_matrix_mulVec_read (Subtype.val : S → Fin n) B
      (grassmannianPivotMatrix_normalized S W F h)
    exact (hRead x j).symm.trans ((congrFun hxy j.val).trans (hRead y j))
  rw [LinearMap.finrank_range_of_inj hInj, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hS]
  exact (Submodule.finrank_map_le _ _).trans ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).finrank_map_eq W.val).le
    |>.trans W.property.le

/-- Any normalized representative of the image plane proves that the
pivot chart contains that plane and frame. -/
theorem grassmannianPivotOpen_of_normalizedMatrix (S : Finset (Fin n))
    (W : GrassmannianSpace (Space n) r) (F : Square n) (B : Matrix (Fin n) S ℂ)
    (hNorm : B.submatrix (Subtype.val : S → Fin n) id = 1)
    (hRange : B.mulVecLin.range = (grassmannianCoordinatePlane W).map F.mulVecLin) :
    GrassmannianPivotOpen S W F := by
  intro x
  have hMem : B.mulVecLin x.ofLp ∈ (grassmannianCoordinatePlane W).map F.mulVecLin :=
    hRange ▸ LinearMap.mem_range_self B.mulVecLin x.ofLp
  obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := hMem
  refine ⟨v, PiLp.ext (fun j ↦ ?_)⟩
  change euclideanPivotRestriction S (schubertEuclideanMatrix F (W.projector v)) j = x j
  rw [euclideanPivotRestriction_apply, show W.projector v = v from Submodule.starProjection_eq_self_iff.mpr hv,
    schubertEuclideanMatrix_apply]
  exact (congrFun he j.val).trans (normalized_matrix_mulVec_read (Subtype.val : S → Fin n) B hNorm x.ofLp j)

/-- A normalized rectangular matrix is determined by its column span. -/
theorem normalized_matrix_eq_of_range_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → Fin n) (B C : Matrix (Fin n) ι ℂ)
    (hB : B.submatrix t id = 1) (hC : C.submatrix t id = 1)
    (hRange : B.mulVecLin.range = C.mulVecLin.range) : B = C := by
  apply Matrix.ext
  intro i j
  let e : ι → ℂ := Pi.single j 1
  have hMem : B.mulVecLin e ∈ C.mulVecLin.range := hRange ▸ LinearMap.mem_range_self B.mulVecLin e
  obtain ⟨x, hx⟩ := hMem
  have hxe : x = e := by
    funext k
    exact (normalized_matrix_mulVec_read t C hC x k).symm.trans
      ((congrFun hx (t k)).trans (normalized_matrix_mulVec_read t B hB e k))
  rw [hxe] at hx
  change C *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1 at hx
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hx
  exact (congrFun hx i).symm

end QtSelection.LR.Horn
