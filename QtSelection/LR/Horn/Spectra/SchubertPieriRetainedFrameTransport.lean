import QtSelection.LR.Horn.Spectra.SchubertPieriHeadFrameTransport
import QtSelection.LR.Horn.Spectra.SchubertHeadIncidenceTopology

/-!
# Transport of the retained Schubert frames

At each nonzero pencil parameter a linear homeomorphism of the
retained frame space keeps every weak flag condition and identifies
the moving relative incidence with the stationary coordinate one.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev V (n : ℕ) := Fin n → ℂ
private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

private def changeMiddleFrame (e : V n ≃ₗ[ℂ] V n) (x : Frames n) : Frames n :=
  fun u ↦ if u.1 = 1 then e (fun k ↦ x (1,k,u.2.2)) u.2.1 else x u

private theorem changeMiddleFrame_symm_apply (e : V n ≃ₗ[ℂ] V n) (x : Frames n) :
    changeMiddleFrame e.symm (changeMiddleFrame e x) = x := by
  funext u
  obtain ⟨j,i,k⟩ := u
  by_cases h : j = 1
  · subst j
    change e.symm (fun l ↦ changeMiddleFrame e x (1,l,k)) i = x (1,i,k)
    simp only [changeMiddleFrame,ite_true,LinearEquiv.symm_apply_apply]
  · simp [changeMiddleFrame,h]

private def changeMiddleFrameEquiv (e : V n ≃ₗ[ℂ] V n) : Frames n ≃ₗ[ℂ] Frames n where
  toFun := changeMiddleFrame e
  invFun := changeMiddleFrame e.symm
  left_inv := changeMiddleFrame_symm_apply e
  right_inv x := changeMiddleFrame_symm_apply e.symm x
  map_add' x y := by
    funext u
    obtain ⟨j,i,k⟩ := u
    by_cases h : j = 1
    · simp only [changeMiddleFrame,h,ite_true,Pi.add_apply]
      change e ((fun l ↦ x (1,l,k))+(fun l ↦ y (1,l,k))) i = _
      exact congrFun (map_add e _ _) i
    · simp [changeMiddleFrame,h]
  map_smul' a x := by
    funext u
    obtain ⟨j,i,k⟩ := u
    by_cases h : j = 1
    · simp only [changeMiddleFrame,h,ite_true,Pi.smul_apply,RingHom.id_apply]
      change e (a • (fun l ↦ x (1,l,k))) i = _
      exact congrFun (map_smul e a _) i
    · simp [changeMiddleFrame,h]

private theorem parameterFrameMatrix_changeMiddleFrame_ne (e : V n ≃ₗ[ℂ] V n) (x : Frames n)
    (j : Fin 3) (hj : j ≠ 1) : parameterFrameMatrix (changeMiddleFrame e x) j = parameterFrameMatrix x j := by
  ext i k
  simp [parameterFrameMatrix,changeMiddleFrame,hj]

private theorem parameterFrameMatrix_changeMiddleFrame_one (e : V n ≃ₗ[ℂ] V n) (x : Frames n) :
    (parameterFrameMatrix (changeMiddleFrame e x) 1).mulVecLin = e.toLinearMap.comp (parameterFrameMatrix x 1).mulVecLin := by
  have hMat : parameterFrameMatrix (changeMiddleFrame e x) 1 =
      LinearMap.toMatrix' e.toLinearMap * parameterFrameMatrix x 1 := by
    ext i k
    have hc := congrFun (LinearMap.toMatrix'_mulVec e.toLinearMap (fun l ↦ x (1,l,k))) i
    change _ = e (fun l ↦ x (1,l,k)) i at hc
    simpa only [parameterFrameMatrix,Matrix.of_apply,changeMiddleFrame,ite_eq_left rfl,ite_true,
      Matrix.mul_apply,Matrix.mulVec,dotProduct] using hc.symm
  rw [hMat,Matrix.mulVecLin_mul]
  congr 1
  apply LinearMap.ext
  intro v
  change LinearMap.toMatrix' e.toLinearMap *ᵥ v = e.toLinearMap v
  exact LinearMap.toMatrix'_mulVec e.toLinearMap v

private theorem headFlagIncidenceSet_changeMiddleFrame (e : V n ≃ₗ[ℂ] V n)
    (hHead : ∀ a v, e v ∈ coordinateHead n a ↔ v ∈ coordinateHead n a)
    (L : Fin 3 → Finset (Fin n)) (w : GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p) (x : Frames n) :
    (w,changeMiddleFrame e x) ∈ headFlagIncidenceSet L p ↔ (w,x) ∈ headFlagIncidenceSet L p := by
  have hComap (j : Fin 3) (a : ℕ) : (coordinateHead n a).comap (parameterFrameMatrix (changeMiddleFrame e x) j).mulVecLin =
      (coordinateHead n a).comap (parameterFrameMatrix x j).mulVecLin := by
    by_cases hj : j = 1
    · subst j
      rw [parameterFrameMatrix_changeMiddleFrame_one,Submodule.comap_comp]
      congr 1
      exact Submodule.ext (hHead a)
    · rw [parameterFrameMatrix_changeMiddleFrame_ne e x j hj]
  simp only [headFlagIncidenceSet,Set.mem_ofPred_eq]
  constructor
  · intro h j a ha
    have hz := h j a ha
    rw [hComap] at hz
    exact hz
  · intro h j a ha
    rw [hComap]
    exact h j a ha

private theorem injective_pieriReverseRead (n : ℕ) : Function.Injective (pieriReverseRead n) := by
  intro x y h
  funext i
  simpa only [pieriReverseRead_apply,Fin.rev_rev] using congrFun h i.rev

private theorem pieriRelativeMeet_changeMiddleFrame (e : V n ≃ₗ[ℂ] V n)
    (x : Frames n) (W : Submodule ℂ (V n)) (T U : Submodule ℂ (V n))
    (hEx : ∀ v, pieriReverseRead n v ∈ T ↔ pieriReverseRead n (e v) ∈ U) :
    (W.map (parameterFrameMatrix x 1).mulVecLin).map (pieriReverseRead n) ⊓ T ≠ ⊥ ↔
    (W.map (parameterFrameMatrix (changeMiddleFrame e x) 1).mulVecLin).map (pieriReverseRead n) ⊓ U ≠ ⊥ := by
  rw [parameterFrameMatrix_changeMiddleFrame_one,← Submodule.map_comp,
    ← Submodule.map_comp,Submodule.ne_bot_iff,Submodule.ne_bot_iff]
  let F := (parameterFrameMatrix x 1).mulVecLin
  let R := pieriReverseRead n
  have hZero (v : V n) : R (e (F v)) = 0 ↔ R (F v) = 0 := by
    rw [(injective_pieriReverseRead n).eq_iff' R.map_zero,(injective_pieriReverseRead n).eq_iff' R.map_zero]
    exact e.map_eq_zero_iff
  constructor
  · rintro ⟨y,⟨⟨v,hv,rfl⟩,hY⟩,hN⟩
    exact ⟨R (e (F v)),⟨⟨v,hv,rfl⟩,(hEx (F v)).mp hY⟩,(hZero v).not.mpr hN⟩
  · rintro ⟨y,⟨⟨v,hv,rfl⟩,hY⟩,hN⟩
    exact ⟨R (F v),⟨⟨v,hv,rfl⟩,(hEx (F v)).mpr hY⟩,(hZero v).not.mp hN⟩

/-- A fixed nonzero parameter transports the moving relative incidence
to the coordinate one by a linear homeomorphism of the full retained
frame space. In particular, any dense open of stationary frames can be
met inside an arbitrary open neighborhood of moving frames. -/
theorem exists_schubertPieri_retainedFrame_transport (S : Finset (Fin n)) (j : Fin S.card)
    {t : ℂ} (ht : t ≠ 0) :
    ∃ E : Frames n ≃L[ℂ] Frames n,
      (∀ (L : Fin 3 → Finset (Fin n)) (p : ℕ) (w : GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p) (x : Frames n),
        (w,E x) ∈ headFlagIncidenceSet L p ↔ (w,x) ∈ headFlagIncidenceSet L p) ∧
      ∀ (x : Frames n) (W : Submodule ℂ (V n)) (a : ℕ),
        (W.map (parameterFrameMatrix x 1).mulVecLin).map (pieriReverseRead n) ⊓
          coordinatePieriSection S (pieriCoordinateCut S a) (j.val+1) t ≠ ⊥ ↔
        (W.map (parameterFrameMatrix (E x) 1).mulVecLin).map (pieriReverseRead n) ⊓
          (flagCoordinateSubspace (S.erase (position S j)) ⊓ pieriTail ℂ n a) ≠ ⊥ := by
  obtain ⟨e,hHead,hRel⟩ := exists_pieriPencil_headPreserving_transport S j ht
  exact ⟨(changeMiddleFrameEquiv e).toContinuousLinearEquiv,
    fun L _ w x ↦ headFlagIncidenceSet_changeMiddleFrame e hHead L w x,
    fun x W a ↦ pieriRelativeMeet_changeMiddleFrame e x W _ _ (hRel a)⟩

end QtSelection.LR.Horn
