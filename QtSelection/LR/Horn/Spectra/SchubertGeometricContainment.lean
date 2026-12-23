import QtSelection.LR.Horn.Spectra.GeometricHornIndices
import QtSelection.LR.Horn.Spectra.SchubertCoordinateSubspace

/-!
# Diagram containment from geometric Horn incidence

Evaluate the incidence bounds in the standard coordinate flags. Each
input position must be at most the corresponding output position, since
otherwise the tail and head steps would have disjoint support.
-/

noncomputable section

namespace QtSelection.LR.Horn

private theorem slot_le_of_coordinate_bounds {n p : ℕ}
    {X : Submodule ℂ (Fin n → ℂ)} (hX : Module.finrank ℂ X = p)
    (a b : Fin n) (i : Fin p)
    (hA : p-i.val ≤ Module.finrank ℂ ↥(X ⊓ flagCoordinateSubspace (Finset.Ici a)))
    (hB : i.val+1 ≤ Module.finrank ℂ ↥(X ⊓ flagCoordinateSubspace (Finset.Iic b))) : a ≤ b := by
  by_contra! h
  let A := flagCoordinateSubspace (Finset.Ici a)
  let B := flagCoordinateSubspace (Finset.Iic b)
  have hEmpty : Finset.Ici a ∩ Finset.Iic b = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hj
    exact h.not_ge ((Finset.mem_Ici.mp ha).trans (Finset.mem_Iic.mp hb))
  have hAB : Module.finrank ℂ ↥(A ⊓ B) = 0 := by
    change Module.finrank ℂ ↥(flagCoordinateSubspace (Finset.Ici a) ⊓
      flagCoordinateSubspace (Finset.Iic b)) = 0
    rw [flagCoordinateSubspace_inf, finrank_flagCoordinateSubspace, hEmpty, Finset.card_empty]
  have hLower := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ A) (X ⊓ B)
  have hSup := Submodule.finrank_mono (sup_le (inf_le_left : X ⊓ A ≤ X) (inf_le_left : X ⊓ B ≤ X))
  have hInf := Submodule.finrank_mono (inf_le_inf (inf_le_right : X ⊓ A ≤ A) (inf_le_right : X ⊓ B ≤ B))
  rw [hX] at hSup
  rw [hAB] at hInf
  change p-i.val ≤ Module.finrank ℂ ↥(X ⊓ A) at hA
  change i.val+1 ≤ Module.finrank ℂ ↥(X ⊓ B) at hB
  have hi := i.isLt
  omega

private theorem ordered_selected_slot_eq_position {p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (hMono : StrictMono fun i ↦ e (.inl i)) (i : Fin p) :
    e (.inl i) = position (selectedSpectralSlots e) (Fin.cast (card_selectedSpectralSlots e).symm i) := by
  have h := Finset.orderEmbOfFin_unique (card_selectedSpectralSlots e)
    (fun i ↦ (mem_selectedSpectralSlots e _).mpr ⟨i, rfl⟩) hMono
  rw [congrFun h i]
  apply Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr
  rfl

private theorem diagram_le_of_ordered_slots {p q n : ℕ} (e f : Fin p ⊕ Fin q ≃ Fin n)
    (he : StrictMono fun i ↦ e (.inl i)) (hf : StrictMono fun i ↦ f (.inl i))
    (hLe : ∀ i : Fin p, e (.inl i) ≤ f (.inl i)) :
    pi (selectedSpectralSlots e) ≤ pi (selectedSpectralSlots f) := by
  intro c hc
  obtain ⟨a, b⟩ := c
  rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
  have ha : a < p := by
    by_contra! h
    rw [rowLen_pi_eq_zero _ (by rwa [card_selectedSpectralSlots])] at hc
    omega
  let i : Fin p := ⟨a, ha⟩
  let j := Fin.cast (card_selectedSpectralSlots e).symm i
  let k := Fin.cast (card_selectedSpectralSlots f).symm i
  have hr {d : Fin p ⊕ Fin q ≃ Fin n} : (Fin.cast (card_selectedSpectralSlots d).symm i).rev =
      Fin.cast (card_selectedSpectralSlots d).symm i.rev := by
    apply Fin.ext
    simp [Fin.val_rev]
  have hRows : (pi (selectedSpectralSlots e)).rowLen a ≤ (pi (selectedSpectralSlots f)).rowLen a := by
    change (pi (selectedSpectralSlots e)).rowLen j.val ≤ (pi (selectedSpectralSlots f)).rowLen k.val
    rw [rowLen_pi _ j, rowLen_pi _ k, hr, hr,
      ← ordered_selected_slot_eq_position e he, ← ordered_selected_slot_eq_position f hf]
    exact Nat.sub_le_sub_right (hLe i.rev) _
  exact hc.trans_le hRows

/-- Both input diagrams are contained in the output diagram whenever the
three geometric Horn incidences are universally realizable. -/
theorem GeometricHornIndices.diagram_containment {n : ℕ} {I J K : Finset (Fin n)}
    (h : GeometricHornIndices I J K) : pi I ≤ pi K ∧ pi J ≤ pi K := by
  obtain ⟨p, q, eA, eB, eC, _, _, hA, hB, hC, rfl, rfl, rfl, hInc⟩ := h
  obtain ⟨X, hX, hFlag⟩ := hInc (fun _ ↦ LinearMap.id)
  have hTail (e : Fin p ⊕ Fin q ≃ Fin n)
      (ht : ∀ i : Fin p, p-i.val ≤
        Module.finrank ℂ ↥(X ⊓ (flagCoordinateSubspace (Finset.Ici (e (.inl i)))).comap LinearMap.id)) :
      ∀ i : Fin p, e (.inl i) ≤ eC (.inl i) := by
    intro i
    have ha := ht i
    have hb := hFlag 2 i
    change i.val+1 ≤ Module.finrank ℂ
      ↥(X ⊓ (flagCoordinateSubspace (Finset.Iic (eC (.inl i)))).comap LinearMap.id) at hb
    rw [Submodule.comap_id] at ha hb
    exact slot_le_of_coordinate_bounds hX _ _ i ha hb
  exact ⟨diagram_le_of_ordered_slots eA eC hA hC (hTail eA (hFlag 0)),
    diagram_le_of_ordered_slots eB eC hB hC (hTail eB (hFlag 1))⟩

end QtSelection.LR.Horn
