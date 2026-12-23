import QtSelection.LR.Horn.Spectra.SchubertProjectedFrame
import QtSelection.LR.Horn.Spectra.SchubertCellEquiv

/-!
# Continuous normalized Schubert coordinates

Project a frame to the plane by its orthogonal projector and normalize
with inverse Gram matrices. This recovers the usual free Schubert entries
continuously from the plane and from a variable matrix frame.
-/

noncomputable section

open scoped InnerProductSpace Matrix
open Topology

namespace QtSelection.LR.Horn

private abbrev Space (ι : Type*) := EuclideanSpace ℂ ι
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n r : ℕ}

/-- The underlying plane in tuple coordinates. -/
def grassmannianCoordinatePlane (W : GrassmannianSpace (Space (Fin n)) r) :
    Submodule ℂ (Fin n → ℂ) := W.val.map (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap

/-- The continuous linear map defined by a matrix in Euclidean coordinates. -/
def schubertEuclideanMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix ι κ ℂ) : Space κ →L[ℂ] Space ι :=
  F.toEuclideanLin.toContinuousLinearMap

theorem continuous_schubertEuclideanMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] :
    Continuous (schubertEuclideanMatrix (ι := ι) (κ := κ)) := by
  let L : Matrix ι κ ℂ →ₗ[ℂ] (Space κ →L[ℂ] Space ι) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  exact L.continuous_of_finiteDimensional

@[simp] theorem schubertEuclideanMatrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix ι κ ℂ) (z : Space κ) (i : ι) :
    schubertEuclideanMatrix F z i = (F *ᵥ z.ofLp) i := rfl

def euclideanPivotRestriction (S : Finset (Fin n)) : Space (Fin n) →L[ℂ] Space S :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : S ↦ ℂ)).symm : (S → ℂ) →L[ℂ] Space S).comp
    (ContinuousLinearMap.pi (fun i : S ↦ PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n ↦ ℂ) i.val))

theorem euclideanPivotRestriction_apply (S : Finset (Fin n)) (v : Space (Fin n)) (i : S) :
    euclideanPivotRestriction S v i = v i.val := rfl

theorem isUnit_comp_adjoint_of_surjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Space ι →L[ℂ] Space κ) (hB : Function.Surjective B) : IsUnit (B.comp B.adjoint) := by
  have hAdj : Function.Injective B.adjoint := by
    change Function.Injective B.adjoint.toLinearMap
    apply LinearMap.ker_eq_bot.mp
    change B.adjoint.ker = ⊥
    rw [← B.orthogonal_range, show B.range = ⊤ from LinearMap.range_eq_top.mpr hB]
    exact Submodule.top_orthogonal_eq_bot
  have hInj : Function.Injective (B.comp B.adjoint).toLinearMap :=
    B.self_comp_adjoint_injective_iff.mpr hAdj
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩

def projectedPivotRead (S : Finset (Fin n))
    (W : GrassmannianSpace (Space (Fin n)) r) (F : Square n) : Space (Fin n) →L[ℂ] Space S :=
  (euclideanPivotRestriction S).comp ((schubertEuclideanMatrix F).comp W.projector)

def normalizedPivotFrame (S : Finset (Fin n))
    (W : GrassmannianSpace (Space (Fin n)) r) (F : Square n) : Space S →L[ℂ] Space (Fin n) :=
  let B := projectedPivotRead S W F
  ((schubertEuclideanMatrix F).comp W.projector).comp
    (B.adjoint.comp (Ring.inverse (B.comp B.adjoint)))

theorem normalizedPivotFrame_mem (S : Finset (Fin n))
    (W : GrassmannianSpace (Space (Fin n)) r) (F : Square n) (v : Space S) :
    (normalizedPivotFrame S W F v).ofLp ∈ (grassmannianCoordinatePlane W).map F.mulVecLin := by
  let B := projectedPivotRead S W F
  let u := B.adjoint ((Ring.inverse (B.comp B.adjoint)) v)
  have hp : W.projector u ∈ W.val := W.val.starProjection_apply_mem u
  exact ⟨(W.projector u).ofLp, ⟨W.projector u, hp, rfl⟩, rfl⟩

theorem projectedPivotRead_surjective (S : Finset (Fin n))
    (W : GrassmannianSpace (Space (Fin n)) r) (F : Square n)
    (h : flagPosition ((grassmannianCoordinatePlane W).map F.mulVecLin) (coordinateHead n) = S) :
    Function.Surjective (projectedPivotRead S W F) := by
  intro x
  let e := pivotRestrictionEquiv ((grassmannianCoordinatePlane W).map F.mulVecLin) S h
  obtain ⟨y, hy⟩ := e.surjective x.ofLp
  obtain ⟨u, ⟨v, hv, rfl⟩, hu⟩ := y.property
  refine ⟨v, PiLp.ext (fun i ↦ ?_)⟩
  change euclideanPivotRestriction S (schubertEuclideanMatrix F (W.projector v)) i = x i
  rw [euclideanPivotRestriction_apply, show W.projector v = v from Submodule.starProjection_eq_self_iff.mpr hv,
    schubertEuclideanMatrix_apply]
  exact (congrFun hu i.val).trans (congrFun hy i)

theorem normalizedPivotFrame_restrict (S : Finset (Fin n))
    (W : GrassmannianSpace (Space (Fin n)) r) (F : Square n)
    (h : Function.Surjective (projectedPivotRead S W F)) (v : Space S) :
    euclideanPivotRestriction S (normalizedPivotFrame S W F v) = v := by
  let B := projectedPivotRead S W F
  have hInv := Ring.mul_inverse_cancel (B.comp B.adjoint) (isUnit_comp_adjoint_of_surjective B h)
  exact DFunLike.congr_fun hInv v

theorem continuousAt_normalizedPivotFrame (S : Finset (Fin n))
    (W : GrassmannianSpace (Space (Fin n)) r) (F : Square n)
    (h : Function.Surjective (projectedPivotRead S W F)) :
    ContinuousAt (fun x : GrassmannianSpace (Space (Fin n)) r × Square n ↦ normalizedPivotFrame S x.1 x.2)
      (W,F) := by
  let A (x : GrassmannianSpace (Space (Fin n)) r × Square n) :=
    (schubertEuclideanMatrix x.2).comp x.1.projector
  let B (x : GrassmannianSpace (Space (Fin n)) r × Square n) := projectedPivotRead S x.1 x.2
  have hA : Continuous A := (continuous_schubertEuclideanMatrix.comp continuous_snd).clm_comp
    (GrassmannianSpace.continuous_projector.comp continuous_fst)
  have hB : Continuous B := continuous_const.clm_comp hA
  have hAdj : Continuous (fun x ↦ (B x).adjoint) := ContinuousLinearMap.adjoint.continuous.comp hB
  have hGram : Continuous (fun x ↦ (B x).comp (B x).adjoint) := hB.clm_comp hAdj
  have hInv : ContinuousAt (fun x ↦ Ring.inverse ((B x).comp (B x).adjoint)) (W,F) := by
    obtain ⟨u, hu⟩ := isUnit_comp_adjoint_of_surjective (B (W,F)) h
    have hR : ContinuousAt Ring.inverse ((B (W,F)).comp (B (W,F)).adjoint) := by
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    have hGAt : ContinuousAt (fun x ↦ (B x).comp (B x).adjoint) (W,F) := hGram.continuousAt
    exact ContinuousAt.comp' (f := fun x ↦ (B x).comp (B x).adjoint) hR hGAt
  exact hA.continuousAt.clm_comp (hAdj.continuousAt.clm_comp hInv)

/-- The normalized Schubert entries in the image of a Grassmannian plane. -/
def grassmannianSchubertEntries (S : Finset (Fin n))
    (W : GrassmannianSpace (Space (Fin n)) r) (F : Square n) (a : SchubertFreeEntry S) : ℂ :=
  normalizedPivotFrame S W F (WithLp.toLp 2 (Pi.single a.val.2 1)) a.val.1

/-- These entries coincide with the algebraic normalized cell coordinates. -/
theorem grassmannianSchubertEntries_eq (S : Finset (Fin n))
    (W : GrassmannianSpace (Space (Fin n)) r) (F : Square n)
    (h : flagPosition ((grassmannianCoordinatePlane W).map F.mulVecLin) (coordinateHead n) = S) :
    grassmannianSchubertEntries S W F =
      (coordinateSchubertCellEquiv S).symm ⟨(grassmannianCoordinatePlane W).map F.mulVecLin, h⟩ := by
  funext a
  let v : Space S := WithLp.toLp 2 (Pi.single a.val.2 1)
  let U := (grassmannianCoordinatePlane W).map F.mulVecLin
  let w : U := ⟨(normalizedPivotFrame S W F v).ofLp, normalizedPivotFrame_mem S W F v⟩
  have hw : w = (pivotRestrictionEquiv U S h).symm (Pi.single a.val.2 1) := by
    apply (pivotRestrictionEquiv U S h).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    have he := congrArg (fun t : Space S ↦ t i)
      (normalizedPivotFrame_restrict S W F (projectedPivotRead_surjective S W F h) v)
    change (normalizedPivotFrame S W F v).ofLp i.val = v.ofLp i
    simpa only [euclideanPivotRestriction_apply] using he
  exact congrArg (fun z : U ↦ z.val a.val.1) hw

/-- The normalized free entries depend continuously on the plane and
frame near any point of the given exact position. -/
theorem continuousAt_grassmannianSchubertEntries (S : Finset (Fin n))
    (W : GrassmannianSpace (Space (Fin n)) r) (F : Square n)
    (h : flagPosition ((grassmannianCoordinatePlane W).map F.mulVecLin) (coordinateHead n) = S) :
    ContinuousAt (fun x : GrassmannianSpace (Space (Fin n)) r × Square n ↦ grassmannianSchubertEntries S x.1 x.2)
      (W,F) := by
  apply continuousAt_pi.mpr
  intro a
  let hFrame := continuousAt_normalizedPivotFrame S W F (projectedPivotRead_surjective S W F h)
  exact ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n ↦ ℂ) a.val.1).continuous.continuousAt.comp'
    (hFrame.clm_apply continuousAt_const))

end QtSelection.LR.Horn
