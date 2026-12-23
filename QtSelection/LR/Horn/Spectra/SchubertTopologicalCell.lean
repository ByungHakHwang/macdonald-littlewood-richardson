import QtSelection.LR.Horn.Spectra.SchubertNormalizedTopologicalFrame

/-!
# Normalized cells in the compact Grassmannian

Taking the range of the normalized echelon frame is continuous in its
free entries. Its tuple-coordinate plane is the algebraic Schubert cell.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Space (ι : Type*) := EuclideanSpace ℂ ι

variable {n r : ℕ}

/-- Changing the rank index along an equality preserves the Grassmannian topology. -/
def GrassmannianSpace.castRank {ι : Type*} [Fintype ι] (h : r = n) :
    GrassmannianSpace (Space ι) r ≃ₜ GrassmannianSpace (Space ι) n := by
  subst n
  exact Homeomorph.refl _

@[simp] theorem GrassmannianSpace.castRank_val {ι : Type*} [Fintype ι] (h : r = n)
    (W : GrassmannianSpace (Space ι) r) : (GrassmannianSpace.castRank h W).val = W.val := by
  subst n
  rfl

theorem grassmannianCoordinatePlane_injective : Function.Injective (grassmannianCoordinatePlane (n := n) (r := r)) := by
  intro W V h
  apply Subtype.ext
  exact (Submodule.map_injective_of_injective (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).injective) h

theorem continuous_schubertCellMatrix (S : Finset (Fin n)) : Continuous (schubertCellMatrix S) := by
  refine continuous_pi (fun i ↦ continuous_pi (fun j ↦ ?_))
  by_cases hi : i ∈ S
  · simpa only [schubertCellMatrix, Matrix.of_apply, dite_eq_left hi] using continuous_const
  · by_cases hlt : i < j.val
    · simp only [schubertCellMatrix, Matrix.of_apply, dite_eq_right hi, dite_eq_left hlt]
      exact continuous_apply (A := fun _ : SchubertFreeEntry S ↦ ℂ) ⟨(i,j), hi, hlt⟩
    · simpa only [schubertCellMatrix, Matrix.of_apply, dite_eq_right hi, dite_eq_right hlt] using continuous_const

private theorem injective_euclideanSchubertCellFrame (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ) :
    Function.Injective (schubertEuclideanMatrix (schubertCellMatrix S a)) := by
  intro x y h
  apply WithLp.ofLp_injective
  apply injective_schubertCellMatrix_mulVecLin S a
  exact congrArg WithLp.ofLp h

private def euclideanSchubertCellFrame (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ) :
    {A : Space S →L[ℂ] Space (Fin n) // Function.Injective A} :=
  ⟨schubertEuclideanMatrix (schubertCellMatrix S a), injective_euclideanSchubertCellFrame S a⟩

/-- A point of the compact Grassmannian given by normalized cell entries. -/
def grassmannianSchubertPlane (S : Finset (Fin n)) (hS : S.card = r) (a : SchubertFreeEntry S → ℂ) :
    GrassmannianSpace (Space (Fin n)) r :=
  GrassmannianSpace.castRank (by rw [finrank_euclideanSpace, Fintype.card_coe, hS])
    (GrassmannianSpace.ofInjectiveFrame (euclideanSchubertCellFrame S a))

theorem continuous_grassmannianSchubertPlane (S : Finset (Fin n)) (hS : S.card = r) :
    Continuous (grassmannianSchubertPlane S hS) := by
  apply (GrassmannianSpace.castRank _).continuous.comp
  exact GrassmannianSpace.continuous_ofInjectiveFrame.comp
    ((continuous_schubertEuclideanMatrix.comp (continuous_schubertCellMatrix S)).subtype_mk _)

@[simp] theorem grassmannianCoordinatePlane_schubertPlane (S : Finset (Fin n)) (hS : S.card = r)
    (a : SchubertFreeEntry S → ℂ) :
    grassmannianCoordinatePlane (grassmannianSchubertPlane S hS a) = (schubertCellMatrix S a).mulVecLin.range := by
  unfold grassmannianCoordinatePlane grassmannianSchubertPlane
  rw [GrassmannianSpace.castRank_val]
  change ((schubertEuclideanMatrix (schubertCellMatrix S a)).toLinearMap.range).map _ = _
  ext v
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z.ofLp, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨schubertEuclideanMatrix (schubertCellMatrix S a) (WithLp.toLp 2 z), ⟨WithLp.toLp 2 z, rfl⟩, rfl⟩

end QtSelection.LR.Horn
