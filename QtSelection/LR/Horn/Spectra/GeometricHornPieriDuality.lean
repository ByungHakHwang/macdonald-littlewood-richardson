import QtSelection.LR.Horn.Spectra.GeometricHornCodimOne
import QtSelection.LR.Horn.Spectra.SchubertTopDegreeBridge

/-!
# Pieri duality for geometric Horn tests

Reflected complementation transposes the index diagrams. It therefore
transports a one-row Schubert comparison to the one-column comparison.
-/

namespace QtSelection.LR.Horn

variable {n : ℕ}

private theorem compl_map_rev (S : Finset (Fin n)) :
    (S.map Fin.revPerm.toEmbedding)ᶜ = Sᶜ.map Fin.revPerm.toEmbedding := by
  ext i
  simp only [Finset.mem_compl, Finset.mem_map_equiv, Fin.revPerm_symm]

private theorem position_eq_rev_of_map_rev {S T : Finset (Fin n)}
    (h : T = S.map Fin.revPerm.toEmbedding) (i : Fin T.card) :
    position T i = (position S ((Fin.cast (by rw [h, Finset.card_map]) i).rev)).rev := by
  have hCard : T.card = S.card := by rw [h, Finset.card_map]
  have hOrd : (fun j : Fin S.card ↦ (position S j.rev).rev) = T.orderEmbOfFin hCard := by
    apply Finset.orderEmbOfFin_unique
    · intro j
      rw [h]
      exact Finset.mem_map.mpr ⟨position S j.rev, position_mem S j.rev, rfl⟩
    · intro j k hjk
      exact Fin.rev_lt_rev.mpr ((position S).strictMono (Fin.rev_lt_rev.mpr hjk))
  have hPos := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
    (h := rfl) (h' := hCard) (i := i) (j := Fin.cast hCard i)).mpr rfl
  exact hPos.trans (congrFun hOrd _).symm

/-- Reversing the ambient order exchanges the selected and unselected
order relations defining `pi` and `tau`. -/
theorem pi_map_rev_eq_tau (S : Finset (Fin n)) : pi (S.map Fin.revPerm.toEmbedding) = tau S := by
  let T := S.map Fin.revPerm.toEmbedding
  have hCard : T.card = S.card := Finset.card_map _
  have hComp : Tᶜ = Sᶜ.map Fin.revPerm.toEmbedding := compl_map_rev S
  have hCompCard : Tᶜ.card = Sᶜ.card := by rw [hComp, Finset.card_map]
  have hPos (i : Fin T.card) : position T i.rev = (position S (Fin.cast hCard i)).rev := by
    rw [position_eq_rev_of_map_rev (show T = S.map Fin.revPerm.toEmbedding from rfl),
      Fin.cast_rev, Fin.rev_rev]
  have hPosComp (j : Fin Tᶜ.card) :
      position Tᶜ j = (position Sᶜ (Fin.cast hCompCard j).rev).rev :=
    position_eq_rev_of_map_rev hComp j
  apply SetLike.ext
  rintro ⟨i, j⟩
  change (i, j) ∈ pi T ↔ (i, j) ∈ tau S
  rw [mem_pi, mem_tau]
  constructor
  · rintro ⟨hi, hj, hlt⟩
    refine ⟨hCard ▸ hi, hCompCard ▸ hj, ?_⟩
    rw [hPos, hPosComp, Fin.rev_lt_rev] at hlt
    exact hlt
  · rintro ⟨hi, hj, hlt⟩
    refine ⟨hCard.symm ▸ hi, hCompCard.symm ▸ hj, ?_⟩
    rw [hPos, hPosComp, Fin.rev_lt_rev]
    exact hlt

/-- Reflected complementation of the selected positions transposes their index diagram. -/
@[simp] theorem pi_reflectedComplement (S : Finset (Fin n)) :
    pi (reflectedComplement S) = (pi S).transpose := by
  rw [reflectedComplement, pi_map_rev_eq_tau]
  have h := congrArg YoungDiagram.transpose (pi_compl_eq_transpose_tau Sᶜ)
  simpa only [compl_compl, YoungDiagram.transpose_transpose] using h.symm

/-- The index-set LR coefficient is invariant under reflected complementation. -/
@[simp] theorem coefficient_pi_reflectedComplement (I J K : Finset (Fin n)) :
    coefficient (pi (reflectedComplement I)) (pi (reflectedComplement J))
      (pi (reflectedComplement K)) = coefficient (pi I) (pi J) (pi K) := by
  simp only [pi_reflectedComplement, coefficient_transpose]

/-- The degree-equality condition is invariant under reflected complementation. -/
theorem degree_eq_reflectedComplement_iff (I J K : Finset (Fin n)) :
    (pi (reflectedComplement K)).card = (pi (reflectedComplement I)).card +
      (pi (reflectedComplement J)).card ↔ (pi K).card = (pi I).card + (pi J).card := by
  simp only [pi_reflectedComplement, YoungDiagram.card_transpose]

/-- The horizontal comparison for the reflected index sets gives the
vertical comparison for the original index sets. -/
theorem geometricHornIndices_iff_coefficient_pos_of_column_of_row
    {I J K : Finset (Fin n)} {d : ℕ} (hColumn : pi J = (rowShape d).transpose)
    (hRow : GeometricHornIndices (reflectedComplement I) (reflectedComplement J)
        (reflectedComplement K) ↔
      0 < coefficient (pi (reflectedComplement I)) (rowShape d) (pi (reflectedComplement K))) :
    GeometricHornIndices I J K ↔ 0 < coefficient (pi I) (pi J) (pi K) := by
  have hShape : pi (reflectedComplement J) = rowShape d := by
    rw [pi_reflectedComplement, hColumn, YoungDiagram.transpose_transpose]
  rw [← geometricHornIndices_reflectedComplement_iff, ← coefficient_pi_reflectedComplement, hShape]
  exact hRow

/-- The top-degree Schubert comparison in ranks at most half the ambient
dimension implies the comparison in every proper rank. -/
theorem topDegreeSchubertLR_of_card_le_half
    (hLower : ∀ I J K : Finset (Fin n), I.card = K.card → J.card = K.card →
      0 < K.card → K.card < n → K.card ≤ n / 2 →
      (pi K).card = (pi I).card + (pi J).card →
      (GeometricHornIndices I J K ↔ 0 < coefficient (pi I) (pi J) (pi K))) :
    TopDegreeSchubertLR n := by
  intro I J K hI hJ hK₀ hKn hDegree
  by_cases hSmall : K.card ≤ n / 2
  · exact hLower I J K hI hJ hK₀ hKn hSmall hDegree
  · have hDegree' := (degree_eq_reflectedComplement_iff I J K).mpr hDegree
    have h := hLower (reflectedComplement I) (reflectedComplement J) (reflectedComplement K)
      (by simp [hI]) (by simp [hJ]) (by rw [card_reflectedComplement]; omega)
      (by rw [card_reflectedComplement]; omega) (by rw [card_reflectedComplement]; omega) hDegree'
    simpa only [geometricHornIndices_reflectedComplement_iff, coefficient_pi_reflectedComplement] using h

end QtSelection.LR.Horn
