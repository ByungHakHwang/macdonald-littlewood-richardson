import QtSelection.LR.Horn.Spectra.GeometricHornRowCoordinates
import QtSelection.LR.Horn.Spectra.SchubertRowFrameDeterminants

/-!
# Unique row Pieri incidence at standard opposite flags

The augmented determinants give a meeting line with a nonzero part in
each interval. The resulting incident plane is unique on an ordinary open
set of third frames.
-/

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n p q d : ℕ}

/-- The augmented row determinants certify a unique plane for the three
flag incidences in standard head and tail positions. -/
theorem existsUnique_standard_row_incidence_of_augmented_det
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) (hp : 0 < p)
    (hA : Monotone fun i ↦ eA (.inl i)) (hC : Monotone fun i ↦ eC (.inl i))
    (hB : ∀ i : Fin p, (eB (.inl i)).val = i.val + (if i.rev.val = 0 then d else 0))
    (hPos : ∀ i : Fin p, eA (.inl i) ≤ eC (.inl i))
    (hDisjoint : Pairwise fun i j : Fin p ↦ Disjoint
      (Finset.Icc (eA (.inl i)) (eC (.inl i))) (Finset.Icc (eA (.inl j)) (eC (.inl j))))
    (hSum : (∑ i : Fin p, ((eC (.inl i)).val - (eA (.inl i)).val)) = d)
    (t : Fin p)
    (hU : (schubertIntervalSupport (fun i ↦ eA (.inl i)) (fun i ↦ eC (.inl i))).card = (eB (.inl t)).val + 1)
    (B : Square n)
    (hDet : ∀ i : Fin p, (augmentedRowFrame _ (eB (.inl t)) hU (eA (.inl i)) B).det ≠ 0) :
    ∃! W : Submodule ℂ (Vectors n), Module.finrank ℂ W = p ∧
      ∀ j i, splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
        ↥(W ⊓ (flagCoordinateSubspace (splitCoordinateFlagSteps eA eB eC j i)).comap
          (![LinearMap.id, B.mulVecLin, LinearMap.id] j)) := by
  let a (i : Fin p) := eA (.inl i)
  let c (i : Fin p) := eC (.inl i)
  let b := eB (.inl t)
  let U := schubertIntervalSupport a c
  let D := Finset.univ.image a
  have hD : D.Nonempty := ⟨a t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
  have hDU : D ⊆ U := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact (mem_schubertIntervalSupport a c _).mpr ⟨i, le_rfl, hPos i⟩
  have hDet' (i : Fin n) (hi : i ∈ D) : (augmentedRowFrame U b hU i B).det ≠ 0 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hDet j
  obtain ⟨w, hw, hLine, hW⟩ := exists_row_meeting_line U b hU D hD hDU B hDet'
  have hPart (i : Fin p) : (fun j ↦ if j ∈ Finset.Icc (a i) (c i) then w j else 0) ≠ 0 := by
    intro he
    have hEval := congrFun he (a i)
    rw [ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, hPos i⟩)] at hEval
    exact hW _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) hEval
  have hUnique := existsUnique_plane_of_disjoint_schubertIntervals_of_line hA hC hPos hDisjoint hw hLine hPart
  have hWeak {W : Submodule ℂ (Vectors n)} (hW : Module.finrank ℂ W = p)
      (hInc : ∀ j i, splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
        ↥(W ⊓ (flagCoordinateSubspace (splitCoordinateFlagSteps eA eB eC j i)).comap
          (![LinearMap.id, B.mulVecLin, LinearMap.id] j))) :
      Module.finrank ℂ W = p ∧
      (∀ i, p - i.val ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Ici (a i)))) ∧
      (∀ i, i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Iic (c i)))) ∧
      0 < Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (Finset.Ici b)).comap B.mulVecLin) := by
    refine ⟨hW, ?_, ?_, ?_⟩
    · intro i
      have h := hInc 0 i
      change p-i.val ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (Finset.Ici (a i))).comap LinearMap.id) at h
      rwa [Submodule.comap_id] at h
    · intro i
      have h := hInc 2 i
      change i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (Finset.Iic (c i))).comap LinearMap.id) at h
      rwa [Submodule.comap_id] at h
    · exact (Nat.sub_pos_of_lt t.isLt).trans_le (hInc 1 t)
  obtain ⟨W, hRank, hInc⟩ := coordinateFlagIncidence_of_disjoint_row_intervals eA eB eC hp
    hA hC hB hPos hDisjoint hSum B.mulVecLin
  refine ⟨W, ⟨hRank, hInc⟩, ?_⟩
  rintro V ⟨hV, hVI⟩
  exact hUnique.unique (hWeak hV hVI) (hWeak hRank hInc)

private theorem continuous_augmentedRowFrame (U : Finset (Fin n)) (t : Fin n)
    (hU : U.card = t.val + 1) (a : Fin n) :
    Continuous (augmentedRowFrame U t hU a) := by
  apply continuous_matrix
  intro i j
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simpa only [augmentedRowFrame, Matrix.of_apply, Fin.lastCases_last] using
      (continuous_const : Continuous (fun _ : Square n ↦ if U.orderEmbOfFin hU j = a then (1 : ℂ) else 0))
  · simp only [augmentedRowFrame, Matrix.of_apply, Fin.lastCases_castSucc]
    exact (continuous_apply (U.orderEmbOfFin hU j)).comp (continuous_apply (Fin.castLE t.isLt.le k))

/-- In standard opposite coordinates, a neighborhood of the explicit
reference frame has one row Pieri incidence plane for every third frame. -/
theorem eventually_existsUnique_standard_row_incidence
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) (hp : 0 < p)
    (hA : Monotone fun i ↦ eA (.inl i)) (hC : Monotone fun i ↦ eC (.inl i))
    (hB : ∀ i : Fin p, (eB (.inl i)).val = i.val + (if i.rev.val = 0 then d else 0))
    (hPos : ∀ i : Fin p, eA (.inl i) ≤ eC (.inl i))
    (hDisjoint : Pairwise fun i j : Fin p ↦ Disjoint
      (Finset.Icc (eA (.inl i)) (eC (.inl i))) (Finset.Icc (eA (.inl j)) (eC (.inl j))))
    (hSum : (∑ i : Fin p, ((eC (.inl i)).val - (eA (.inl i)).val)) = d)
    (t : Fin p)
    (hU : (schubertIntervalSupport (fun i ↦ eA (.inl i)) (fun i ↦ eC (.inl i))).card = (eB (.inl t)).val + 1) :
    ∀ᶠ B in 𝓝 (rowReferenceFrame _ (eB (.inl t)) hU),
      ∃! W : Submodule ℂ (Vectors n), Module.finrank ℂ W = p ∧
        ∀ j i, splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
          ↥(W ⊓ (flagCoordinateSubspace (splitCoordinateFlagSteps eA eB eC j i)).comap
            (![LinearMap.id, B.mulVecLin, LinearMap.id] j)) := by
  let U := schubertIntervalSupport (fun i ↦ eA (.inl i)) (fun i ↦ eC (.inl i))
  let b := eB (.inl t)
  let a (i : Fin p) := eA (.inl i)
  let O : Set (Square n) := ⋂ i : Fin p, {B | (augmentedRowFrame U b hU (a i) B).det ≠ 0}
  have hOpen : IsOpen O := isOpen_iInter_of_finite (fun i ↦
    isOpen_ne_fun (continuous_augmentedRowFrame U b hU (a i)).matrix_det continuous_const)
  have hRef : rowReferenceFrame U b hU ∈ O := by
    apply mem_iInter.mpr
    intro i
    exact augmentedRowFrame_reference_det_ne_zero U b hU
      ((mem_schubertIntervalSupport _ _ _).mpr ⟨i, le_rfl, hPos i⟩)
  filter_upwards [hOpen.mem_nhds hRef] with B hBO
  exact existsUnique_standard_row_incidence_of_augmented_det eA eB eC hp hA hC hB hPos hDisjoint hSum t hU B
    (fun i ↦ mem_iInter.mp hBO i)

end QtSelection.LR.Horn
