import QtSelection.LR.Horn.Spectra.SchubertHeadIncidenceTopology

/-!
# The inverse frame of an orthogonally dual head flag

Taking the conjugate transpose of the inverse, then reversing its rows,
represents the complementary steps of the original head flag.
-/

noncomputable section

open scoped Matrix InnerProductSpace

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev coord (n : ℕ) := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)

private def euclideanCoordinatesOn (S : Finset (Fin n)) : Submodule ℂ (Space n) :=
  (flagCoordinateSubspace S).comap (coord n).toLinearMap

private theorem mem_euclideanCoordinatesOn (S : Finset (Fin n)) (x : Space n) :
    x ∈ euclideanCoordinatesOn S ↔ ∀ i ∉ S, x i = 0 :=
  mem_flagCoordinateSubspace _ _

private theorem finrank_euclideanCoordinatesOn (S : Finset (Fin n)) :
    Module.finrank ℂ (euclideanCoordinatesOn S) = S.card := by
  rw [euclideanCoordinatesOn, Submodule.comap_equiv_eq_map_symm, (coord n).symm.finrank_map_eq,
    finrank_flagCoordinateSubspace]

private theorem euclideanCoordinatesOn_orthogonal (S : Finset (Fin n)) :
    (euclideanCoordinatesOn S)ᗮ = euclideanCoordinatesOn Sᶜ := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    apply (mem_euclideanCoordinatesOn _ _).mpr
    intro i hi
    have hi' : i ∈ S := by simpa using hi
    have hSingle : EuclideanSpace.single i (1 : ℂ) ∈ euclideanCoordinatesOn S := by
      apply (mem_euclideanCoordinatesOn _ _).mpr
      intro j hj
      have hne : j ≠ i := fun he ↦ hj (he ▸ hi')
      simp [hne]
    rw [Submodule.mem_orthogonal] at hx
    have h := hx _ hSingle
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using h
  · have h := (euclideanCoordinatesOn S).finrank_add_finrank_orthogonal
    rw [finrank_euclideanCoordinatesOn, finrank_euclideanSpace_fin] at h
    rw [finrank_euclideanCoordinatesOn, Finset.card_compl, Fintype.card_fin]
    omega

/-- The step `a` in an inverse matrix frame, read in Euclidean space. -/
def euclideanHeadFrameStep (M : Square n) (a : ℕ) : Submodule ℂ (Space n) :=
  (euclideanCoordinatesOn (spectralPrefix n a)).comap M.toEuclideanLin

theorem euclideanHeadFrameStep_eq_comap (M : Square n) (a : ℕ) : euclideanHeadFrameStep M a =
    ((coordinateHead n a).comap M.mulVecLin).comap (coord n).toLinearMap := rfl

theorem finrank_euclideanHeadFrameStep (M : Square n) (hM : M.det ≠ 0) {a : ℕ} (ha : a ≤ n) :
    Module.finrank ℂ (euclideanHeadFrameStep M a) = a := by
  have hI : Function.Injective M.toEuclideanLin := by
    intro x y h
    apply (coord n).injective
    apply Matrix.mulVec_injective_of_det_ne_zero hM
    exact congrArg (coord n) h
  let e := LinearEquiv.ofInjectiveEndo M.toEuclideanLin hI
  change Module.finrank ℂ ((euclideanCoordinatesOn (spectralPrefix n a)).comap e.toLinearMap) = a
  rw [Submodule.comap_equiv_eq_map_symm, e.symm.finrank_map_eq, finrank_euclideanCoordinatesOn, card_spectralPrefix ha]

private theorem orthogonal_map_toEuclideanLin (M : Square n) (V : Submodule ℂ (Space n)) :
    (V.map M.toEuclideanLin)ᗮ = Vᗮ.comap Mᴴ.toEuclideanLin := by
  ext x
  rw [Submodule.mem_comap, Submodule.mem_orthogonal, Submodule.mem_orthogonal, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  constructor
  · intro h y hy
    rw [LinearMap.adjoint_inner_right]
    exact h _ ⟨y,hy,rfl⟩
  · intro h z hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [← LinearMap.adjoint_inner_right]
    exact h y hy

private theorem comap_toEuclideanLin_eq_map_inverse (M : Square n) (hM : M.det ≠ 0) (V : Submodule ℂ (Space n)) :
    V.comap M.toEuclideanLin = V.map M⁻¹.toEuclideanLin := by
  have hLeft (x : Space n) : M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hRight (x : Space n) : M.toEuclideanLin (M⁻¹.toEuclideanLin x) = x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM),
      Matrix.toLpLin_one, LinearMap.id_apply]
  ext x
  constructor
  · intro hx
    exact ⟨M.toEuclideanLin x, hx, hLeft x⟩
  · rintro ⟨y, hy, rfl⟩
    change M.toEuclideanLin (M⁻¹.toEuclideanLin y) ∈ V
    rwa [hRight]

private theorem euclideanCoordinatesOn_compl_comap_eq_rev (M : Square n) {a : ℕ} (ha : a ≤ n) :
    (euclideanCoordinatesOn (spectralPrefix n (n-a))ᶜ).comap M.toEuclideanLin =
      euclideanHeadFrameStep (M.submatrix Fin.rev id) a := by
  have hRev (i : Fin n) : i.rev ∉ spectralPrefix n a ↔ i ∈ spectralPrefix n (n-a) := by
    rw [mem_spectralPrefix, mem_spectralPrefix, Fin.val_rev]
    have := i.isLt
    omega
  ext x
  simp only [euclideanHeadFrameStep, Submodule.mem_comap, mem_euclideanCoordinatesOn, Finset.notMem_compl]
  have hPoint (i : Fin n) : (Matrix.toEuclideanLin (M.submatrix Fin.rev id) x) i = (M.toEuclideanLin x) i.rev := rfl
  constructor
  · intro h i hi
    rw [hPoint]
    exact h i.rev ((hRev i.rev).mp (by simpa only [Fin.rev_rev] using hi))
  · intro h i hi
    have := h i.rev ((hRev i).mpr hi)
    rwa [hPoint, Fin.rev_rev] at this

/-- Reverse the rows of the adjoint inverse to represent the complementary flag. -/
def dualHeadFrameMatrix (M : Square n) : Square n := M⁻¹ᴴ.submatrix Fin.rev id

theorem euclideanHeadFrameStep_orthogonal_eq_dual (M : Square n) (hM : M.det ≠ 0) {a : ℕ} (ha : a ≤ n) :
    (euclideanHeadFrameStep M (n-a))ᗮ = euclideanHeadFrameStep (dualHeadFrameMatrix M) a := by
  rw [euclideanHeadFrameStep, comap_toEuclideanLin_eq_map_inverse M hM, orthogonal_map_toEuclideanLin,
    euclideanCoordinatesOn_orthogonal]
  exact euclideanCoordinatesOn_compl_comap_eq_rev _ ha

end QtSelection.LR.Horn
