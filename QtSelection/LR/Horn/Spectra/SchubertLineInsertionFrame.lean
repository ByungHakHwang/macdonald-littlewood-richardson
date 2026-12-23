import QtSelection.LR.Horn.Spectra.SchubertPrependLine

/-!
# A frame for the flag obtained by prepending a line

Replacing the final coordinate vector by a transverse vector preserves
the earlier head steps. Rotating the resulting basis puts this vector
first and gives a frame for the prepended flag.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Vectors (n : ℕ) := Fin (n+1) → ℂ

/-- Replace the final standard basis vector by the specified vector. -/
def replaceLastCoordinate (v : Vectors n) : Vectors n →ₗ[ℂ] Vectors n :=
  LinearMap.id + (LinearMap.proj (Fin.last n)).smulRight (v - Pi.single (Fin.last n) 1)

theorem replaceLastCoordinate_apply (v x : Vectors n) :
    replaceLastCoordinate v x = x + x (Fin.last n) • (v - Pi.single (Fin.last n) 1) := rfl

private theorem replaceLastCoordinate_apply_last (v x : Vectors n) :
    replaceLastCoordinate v x (Fin.last n) = x (Fin.last n) * v (Fin.last n) := by
  rw [replaceLastCoordinate_apply]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul]
  ring

theorem injective_replaceLastCoordinate (v : Vectors n) (hv : v (Fin.last n) ≠ 0) :
    Function.Injective (replaceLastCoordinate v) := by
  intro x y h
  have hAt := congrFun h (Fin.last n)
  rw [replaceLastCoordinate_apply_last, replaceLastCoordinate_apply_last] at hAt
  rw [replaceLastCoordinate_apply, replaceLastCoordinate_apply, mul_right_cancel₀ hv hAt] at h
  exact add_right_cancel h

/-- If the line is transverse to the final proper head step, replacing the
final basis vector gives a linear equivalence. -/
def replaceLastCoordinateEquiv (v : Vectors n) (hv : v (Fin.last n) ≠ 0) : Vectors n ≃ₗ[ℂ] Vectors n :=
  LinearEquiv.ofInjectiveEndo (replaceLastCoordinate v) (injective_replaceLastCoordinate v hv)

private theorem replaceLastCoordinate_single (v : Vectors n) :
    replaceLastCoordinate v (Pi.single (Fin.last n) 1) = v := by
  rw [replaceLastCoordinate_apply, Pi.single_eq_same, one_smul]
  abel

private theorem map_coordinateHead_replaceLastCoordinate (v : Vectors n) {k : ℕ} (hk : k ≤ n) :
    (coordinateHead (n+1) k).map (replaceLastCoordinate v) = coordinateHead (n+1) k := by
  have he (x : Vectors n) (hx : x ∈ coordinateHead (n+1) k) : replaceLastCoordinate v x = x := by
    have hLast : x (Fin.last n) = 0 := (mem_flagCoordinateSubspace _ _).mp hx _ (by
      simp [mem_spectralPrefix, not_lt_of_ge hk])
    rw [replaceLastCoordinate_apply, hLast, zero_smul, add_zero]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [he y hy]
  · intro hx
    exact ⟨x, hx, he x hx⟩

private theorem finRotate_mem_succ_prefix_iff {j : Fin (n+1)} {k : ℕ} :
    finRotate (n+1) j ∈ spectralPrefix (n+1) (k+1) ↔
      j ∈ insert (Fin.last n) (spectralPrefix (n+1) k) := by
  rw [mem_spectralPrefix, Finset.mem_insert, mem_spectralPrefix]
  by_cases h : j = Fin.last n
  · rw [h, finRotate_last]
    simp
  · have hJ : j.val < n := by
      have hj := j.isLt
      have hn : j.val ≠ n := fun he ↦ h (Fin.ext he)
      omega
    have hE : (finRotate (n+1) j).val = j.val+1 := congrArg Fin.val (finRotate_of_lt hJ)
    simp only [h, false_or, hE]
    omega

private theorem map_coordinateHead_finRotate (k : ℕ) :
    (coordinateHead (n+1) (k+1)).map (LinearEquiv.funCongrLeft ℂ ℂ (finRotate (n+1))).toLinearMap =
      flagCoordinateSubspace (insert (Fin.last n) (spectralPrefix (n+1) k)) := by
  let e := finRotate (n+1)
  let R := LinearEquiv.funCongrLeft ℂ ℂ e
  ext x
  obtain ⟨v, rfl⟩ := R.surjective x
  change R v ∈ (coordinateHead (n+1) (k+1)).map R.toLinearMap ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, he⟩
    have hwv : w = v := R.injective he
    subst w
    apply (mem_flagCoordinateSubspace _ _).mpr
    intro j hj
    exact (mem_flagCoordinateSubspace _ _).mp hw (e j) (fun hj' ↦ hj (finRotate_mem_succ_prefix_iff.mp hj'))
  · intro hv
    refine ⟨v, (mem_flagCoordinateSubspace _ _).mpr ?_, rfl⟩
    intro j hj
    obtain ⟨i, rfl⟩ := e.surjective j
    exact (mem_flagCoordinateSubspace _ _).mp hv i (fun hi ↦ hj (finRotate_mem_succ_prefix_iff.mpr hi))

/-- Inserting the transverse line first, followed by the original head
vectors, gives the forward linear frame of the prepended flag. -/
def prependCoordinateLineFrame (v : Vectors n) (hv : v (Fin.last n) ≠ 0) : Vectors n ≃ₗ[ℂ] Vectors n :=
  (LinearEquiv.funCongrLeft ℂ ℂ (finRotate (n+1))).trans (replaceLastCoordinateEquiv v hv)

theorem map_coordinateHead_prependCoordinateLineFrame (v : Vectors n) (hv : v (Fin.last n) ≠ 0)
    {k : ℕ} (hk : k ≤ n) : (coordinateHead (n+1) (k+1)).map (prependCoordinateLineFrame v hv).toLinearMap =
      Submodule.span ℂ {v} ⊔ coordinateHead (n+1) k := by
  change (coordinateHead (n+1) (k+1)).map ((replaceLastCoordinate v).comp
    (LinearEquiv.funCongrLeft ℂ ℂ (finRotate (n+1))).toLinearMap) = _
  rw [Submodule.map_comp, map_coordinateHead_finRotate, flagCoordinateSubspace_eq_span, Finset.coe_insert,
    Set.image_insert_eq, Submodule.span_insert, ← flagCoordinateSubspace_eq_span, Submodule.map_sup,
    Submodule.map_span, Set.image_singleton, Pi.basisFun_apply]
  change Submodule.span ℂ {(replaceLastCoordinate v) (Pi.single (Fin.last n) 1)} ⊔
    (coordinateHead (n+1) k).map (replaceLastCoordinate v) = _
  rw [replaceLastCoordinate_single, map_coordinateHead_replaceLastCoordinate v hk]

end QtSelection.LR.Horn
