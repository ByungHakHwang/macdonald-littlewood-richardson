import QtSelection.LR.Horn.Spectra.SchubertRowIntervalIndices
import QtSelection.LR.Horn.Spectra.SchubertDisjointIntervals
import QtSelection.LR.Horn.Spectra.SchubertGeometricContainment

/-!
# Row Pieri incidence in opposite coordinate frames

The row condition requires a meeting with just one subspace. The union of
the opposite flag intervals gives the dimension threshold for that meeting.
-/

noncomputable section

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ

variable {n p q d : ℕ}

private theorem card_le_finrank_coordinate_comap (S : Finset (Fin n)) (B : Vectors n →ₗ[ℂ] Vectors n) :
    S.card ≤ Module.finrank ℂ ((flagCoordinateSubspace S).comap B) := by
  let P := flagCoordinateSubspace S
  let f := P.mkQ.comp B
  have hKer : f.ker = P.comap B := by rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hQ := P.finrank_quotient_add_finrank
  have hR := f.finrank_range_add_finrank_ker
  have hL := Submodule.finrank_le f.range
  rw [hKer, Module.finrank_fin_fun] at hR
  change _ + Module.finrank ℂ (flagCoordinateSubspace S) = _ at hQ
  rw [finrank_flagCoordinateSubspace, Module.finrank_fin_fun] at hQ
  change S.card ≤ Module.finrank ℂ (P.comap B)
  omega

private theorem exists_coordinate_comap_eq_of_card_eq (S T : Finset (Fin n)) (h : S.card = T.card) :
    ∃ B : Vectors n →ₗ[ℂ] Vectors n,
      (flagCoordinateSubspace S).comap B = flagCoordinateSubspace T := by
  have hc : Sᶜ.card = Tᶜ.card := by rw [Finset.card_compl, Finset.card_compl, h]
  let s := orderedSplit S S.card Sᶜ.card rfl rfl
  let t := orderedSplit T S.card Sᶜ.card h.symm hc.symm
  let e := s.symm.trans t
  have hS : selectedSpectralSlots s = S := selectedSpectralSlots_orderedSplit _ _ _
  have hT : selectedSpectralSlots t = T := selectedSpectralSlots_orderedSplit _ _ _
  have he (j : Fin n) : j ∈ S ↔ e j ∈ T := by
    rw [← hS, ← hT, mem_selectedSpectralSlots, mem_selectedSpectralSlots]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by simp [e]⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, e.injective (by simpa [e] using hi)⟩
  refine ⟨(LinearEquiv.funCongrLeft ℂ ℂ e).toLinearMap, ?_⟩
  ext v
  rw [Submodule.mem_comap, mem_flagCoordinateSubspace, mem_flagCoordinateSubspace]
  change (∀ j ∉ S, v (e j) = 0) ↔ _
  constructor
  · intro hv j hj
    have hp : e.symm j ∉ S := fun hmem ↦ hj (by simpa using (he (e.symm j)).mp hmem)
    simpa using hv (e.symm j) hp
  · intro hv j hj
    exact hv (e j) (mt (he j).mpr hj)

private theorem row_final_position {b : Fin p → Fin n} (hp : 0 < p)
    (hb : ∀ i : Fin p, (b i).val = i.val + (if i.rev.val = 0 then d else 0)) :
    let t : Fin p := ⟨p - 1, by omega⟩
    (b t).val = p - 1 + d ∧ ∀ i ≠ t, (b i).val = i.val := by
  let t : Fin p := ⟨p - 1, by omega⟩
  have ht : t.rev.val = 0 := by rw [Fin.val_rev]; dsimp [t]; omega
  have htB : (b t).val = p - 1 + d := by
    have h := hb t
    rw [ht, ite_eq_left rfl] at h
    exact h
  refine ⟨htB, fun i hi ↦ ?_⟩
  have hi' : i.rev.val ≠ 0 := fun hir ↦ hi (Fin.rev_injective (Fin.ext (hir.trans ht.symm)))
  simp only [hb i, ite_eq_right hi', add_zero]

/-- A row-sized third condition can be imposed at arbitrary frames for
that condition when the opposite coordinate intervals are disjoint. -/
theorem coordinateFlagIncidence_of_disjoint_row_intervals
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) (hp : 0 < p)
    (hA : Monotone fun i ↦ eA (.inl i)) (hC : Monotone fun i ↦ eC (.inl i))
    (hB : ∀ i : Fin p, (eB (.inl i)).val = i.val + (if i.rev.val = 0 then d else 0))
    (hPos : ∀ i : Fin p, eA (.inl i) ≤ eC (.inl i))
    (hDisjoint : Pairwise fun i j : Fin p ↦ Disjoint
      (Finset.Icc (eA (.inl i)) (eC (.inl i))) (Finset.Icc (eA (.inl j)) (eC (.inl j))))
    (hSum : (∑ i : Fin p, ((eC (.inl i)).val - (eA (.inl i)).val)) = d)
    (B : Vectors n →ₗ[ℂ] Vectors n) :
    CoordinateFlagIncidence p (splitCoordinateFlagSteps eA eB eC)
      (splitCoordinateFlagDimensions p) ![LinearMap.id, B, LinearMap.id] := by
  let a (i : Fin p) := eA (.inl i)
  let c (i : Fin p) := eC (.inl i)
  let b (i : Fin p) := eB (.inl i)
  let t : Fin p := ⟨p - 1, by omega⟩
  have hLast := row_final_position hp hB
  change (b t).val = p - 1 + d ∧ ∀ i ≠ t, (b i).val = i.val at hLast
  let H (i : Fin p) := (flagCoordinateSubspace (Finset.Ici (b i))).comap B
  have hDim (i : Fin p) : n - (b i).val ≤ Module.finrank ℂ (H i) := by
    rw [← Fin.card_Ici]
    exact card_le_finrank_coordinate_comap _ B
  have hSupport : (schubertIntervalSupport a c).card = p + d := by
    rw [card_schubertIntervalSupport_of_disjoint hPos hDisjoint]
    exact congrArg (p + ·) hSum
  have hSize := hDim t
  rw [hLast.1] at hSize
  have hCap : n < Module.finrank ℂ (H t) + (schubertIntervalSupport a c).card := by
    rw [hSupport]
    omega
  obtain ⟨W, hW, hTail, hHead, hMeeting⟩ := exists_plane_of_disjoint_schubertIntervals
    hA hC hPos hDisjoint hCap
  refine ⟨W, hW, fun j i ↦ ?_⟩
  fin_cases j
  · change p - i.val ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (Finset.Ici (a i))).comap LinearMap.id)
    rw [Submodule.comap_id]
    exact hTail i
  · change p - i.val ≤ Module.finrank ℂ ↥(W ⊓ H i)
    by_cases hi : i = t
    · subst i
      change 0 < Module.finrank ℂ ↥(W ⊓ H t) at hMeeting
      have hVal : t.val = p - 1 := rfl
      omega
    · have hR := hDim i
      rw [hLast.2 i hi] at hR
      have hSumR := Submodule.finrank_sup_add_finrank_inf_eq W (H i)
      have hSup := Submodule.finrank_le (W ⊔ H i)
      rw [Module.finrank_fin_fun] at hSup
      have hI := (b i).isLt
      rw [hLast.2 i hi] at hI
      have hLower : p + (n - i.val) ≤ n + Module.finrank ℂ ↥(W ⊓ H i) := calc
        _ ≤ Module.finrank ℂ W + Module.finrank ℂ (H i) := add_le_add hW.ge hR
        _ = _ := hSumR.symm
        _ ≤ _ := Nat.add_le_add_right hSup _
      omega
  · change i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (Finset.Iic (c i))).comap LinearMap.id)
    rw [Submodule.comap_id]
    exact hHead i

private theorem not_universal_row_incidence_of_small_support
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) (hp : 0 < p)
    (hB : ∀ i : Fin p, (eB (.inl i)).val = i.val + (if i.rev.val = 0 then d else 0))
    (hSize : (schubertIntervalSupport (fun i ↦ eA (.inl i)) (fun i ↦ eC (.inl i))).card < p+d) :
    ¬ (∀ T : Fin 3 → Vectors n →ₗ[ℂ] Vectors n,
      CoordinateFlagIncidence p (splitCoordinateFlagSteps eA eB eC) (splitCoordinateFlagDimensions p) T) := by
  let a (i : Fin p) := eA (.inl i)
  let c (i : Fin p) := eC (.inl i)
  let t : Fin p := ⟨p - 1, by omega⟩
  let b := eB (.inl t)
  let U := schubertIntervalSupport a c
  have hLast : b.val = p - 1 + d := (row_final_position hp hB).1
  have hS : (Finset.Ici b).card ≤ Uᶜ.card := by
    change U.card < p + d at hSize
    rw [Fin.card_Ici, Finset.card_compl, Fintype.card_fin, hLast]
    omega
  obtain ⟨H, hHU, hH⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨B, hB⟩ := exists_coordinate_comap_eq_of_card_eq _ H hH.symm
  intro hGeom
  obtain ⟨W, hW, hBounds⟩ := hGeom ![LinearMap.id, B, LinearMap.id]
  have hTail (i : Fin p) : p - i.val ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Ici (a i))) := by
    have h := hBounds 0 i
    change p - i.val ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (Finset.Ici (a i))).comap LinearMap.id) at h
    rwa [Submodule.comap_id] at h
  have hHead (i : Fin p) : i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Iic (c i))) := by
    have h := hBounds 2 i
    change i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (Finset.Iic (c i))).comap LinearMap.id) at h
    rwa [Submodule.comap_id] at h
  have hWU : W ≤ flagCoordinateSubspace U := le_flagCoordinateSubspace_schubertIntervalSupport hW hTail hHead
  have hMeet := hBounds 1 t
  change p - t.val ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (Finset.Ici b)).comap B) at hMeet
  rw [hB] at hMeet
  have hCap := Submodule.finrank_mono
    (inf_le_inf hWU (flagCoordinateSubspace_mono hHU))
  have hEmpty : U ∩ Uᶜ = ∅ := by ext i; simp
  rw [flagCoordinateSubspace_inf, hEmpty, finrank_flagCoordinateSubspace, Finset.card_empty] at hCap
  have ht : t.val = p - 1 := rfl
  omega

/-- The horizontal Pieri coefficient is positive for every geometric row
test of top degree. -/
theorem coefficient_pos_of_geometricHornIndices_of_pi_row {I J K : Finset (Fin n)}
    (hGeom : GeometricHornIndices I J K) (hRow : pi J = rowShape d)
    (hDegree : (pi K).card = (pi I).card + d) : 0 < coefficient (pi I) (pi J) (pi K) := by
  have hLe := hGeom.diagram_containment.1
  obtain ⟨p, q, eA, eB, eC, hp, _, hA, hB, hC, rfl, rfl, rfl, hInc⟩ := hGeom
  let I := selectedSpectralSlots eA
  let J := selectedSpectralSlots eB
  let K := selectedSpectralSlots eC
  have hI : I.card = p := card_selectedSpectralSlots eA
  have hJ : J.card = p := card_selectedSpectralSlots eB
  have hK : K.card = p := card_selectedSpectralSlots eC
  have ha := split_inl_eq_orderEmb eA hA
  have hb := split_inl_eq_orderEmb eB hB
  have hc := split_inl_eq_orderEmb eC hC
  change (fun i : Fin p ↦ eA (.inl i)) = I.orderEmbOfFin hI at ha
  change (fun i : Fin p ↦ eB (.inl i)) = J.orderEmbOfFin hJ at hb
  change (fun i : Fin p ↦ eC (.inl i)) = K.orderEmbOfFin hK at hc
  have hPos := slots_le_of_pi_le I K hI hK hLe
  have hSum := sum_sub_of_pi_card_add I K hI hK hPos hDegree
  have hRowSlots (i : Fin p) : (eB (.inl i)).val = i.val + (if i.rev.val = 0 then d else 0) := by
    rw [show eB (.inl i) = J.orderEmbOfFin hJ i from congrFun hb i]
    exact row_slots_of_pi_eq_rowShape J hJ hRow i
  have hDisjoint : Pairwise fun i j : Fin p ↦ Disjoint
      (Finset.Icc (I.orderEmbOfFin hI i) (K.orderEmbOfFin hK i))
      (Finset.Icc (I.orderEmbOfFin hI j) (K.orderEmbOfFin hK j)) := by
    intro i j hij
    by_contra hOverlap
    have hNonempty : ((Finset.Icc (I.orderEmbOfFin hI i) (K.orderEmbOfFin hK i)) ∩
        Finset.Icc (I.orderEmbOfFin hI j) (K.orderEmbOfFin hK j)).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt Finset.disjoint_iff_inter_eq_empty.mpr hOverlap)
    have hLt := card_schubertIntervalSupport_lt_of_overlap hij hNonempty
    rw [sum_card_schubertIntervals hPos, hSum, ← ha, ← hc] at hLt
    exact not_universal_row_incidence_of_small_support eA eB eC hp hRowSlots hLt hInc
  have hStrip := (horizontalStrip_pi_iff_disjoint_intervals I K hI hK).mpr ⟨hPos, hDisjoint⟩
  rw [hRow, (coefficient_rowShape_eq_one_iff _ _ _).mpr ⟨hStrip, hDegree⟩]
  exact Nat.one_pos

end QtSelection.LR.Horn
