import QtSelection.LR.Horn.Spectra.SchubertHeadIntersectionNumbers

/-!
# Duality of actual Schubert intersection numbers

Reversing the selected positions exchanges the input and output conventions.
Permuting the three head flags thus exchanges the two inputs, or exchanges
the second input with the dual of the output.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The positions of a Schubert label in the output convention. -/
def schubertLabelSlots (hp : p ≤ n) (A : SchubertLabel n p) : Finset (Fin n) :=
  ((piRectangleEquiv hp).symm A).val

@[simp] theorem card_schubertLabelSlots (hp : p ≤ n) (A : SchubertLabel n p) :
    (schubertLabelSlots hp A).card = p := ((piRectangleEquiv hp).symm A).property

@[simp] theorem pi_schubertLabelSlots (hp : p ≤ n) (A : SchubertLabel n p) :
    pi (schubertLabelSlots hp A) = A.val :=
  congrArg Subtype.val ((piRectangleEquiv hp).apply_symm_apply A)

/-- Reversing the positions of a rectangle label defines its Poincaré dual. -/
def schubertLabelDual (hp : p ≤ n) (A : SchubertLabel n p) : SchubertLabel n p :=
  piRectangleEquiv hp ⟨(schubertLabelSlots hp A).map Fin.revPerm.toEmbedding, by simp⟩

@[simp] theorem schubertLabelSlots_dual (hp : p ≤ n) (A : SchubertLabel n p) :
    schubertLabelSlots hp (schubertLabelDual hp A) = (schubertLabelSlots hp A).map Fin.revPerm.toEmbedding := by
  simp [schubertLabelSlots, schubertLabelDual]

private theorem map_rev_map_rev (S : Finset (Fin n)) :
    (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
  ext i
  simp [Fin.rev_rev]

@[simp] theorem schubertLabelDual_dual (hp : p ≤ n) (A : SchubertLabel n p) :
    schubertLabelDual hp (schubertLabelDual hp A) = A := by
  apply Subtype.ext
  rw [← pi_schubertLabelSlots hp (schubertLabelDual hp (schubertLabelDual hp A)),
    schubertLabelSlots_dual, schubertLabelSlots_dual, map_rev_map_rev, pi_schubertLabelSlots]

theorem card_schubertLabel_add_dual (hp : p ≤ n) (A : SchubertLabel n p) :
    A.val.card + (schubertLabelDual hp A).val.card = p*(n-p) := by
  let S := schubertLabelSlots hp A
  have hCard : S.card = p := card_schubertLabelSlots hp A
  have h := card_pi_add_compl S
  rw [Finset.card_compl, Fintype.card_fin, hCard, pi_schubertLabelSlots] at h
  rw [← pi_schubertLabelSlots hp (schubertLabelDual hp A), schubertLabelSlots_dual,
    pi_map_rev_eq_tau, ← YoungDiagram.card_transpose (tau _), ← pi_compl_eq_transpose_tau]
  exact h

/-- The head flag position sets corresponding to two inputs and one output. -/
def schubertTripleHeadIndices (hp : p ≤ n) (A B C : SchubertLabel n p) : Fin 3 → Finset (Fin n) :=
  ![schubertLabelSlots hp (schubertLabelDual hp A), schubertLabelSlots hp (schubertLabelDual hp B),
    schubertLabelSlots hp C]

@[simp] theorem card_schubertTripleHeadIndices (hp : p ≤ n) (A B C : SchubertLabel n p) (j : Fin 3) :
    (schubertTripleHeadIndices hp A B C j).card = p := by
  fin_cases j <;> simp [schubertTripleHeadIndices]

theorem schubertTripleHeadIndices_degree_bound (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hDeg : C.val.card = A.val.card + B.val.card) :
    p*(n-p) + ∑ j, (pi (schubertTripleHeadIndices hp A B C j)).card ≤
      Fintype.card (Fin 3) * (p*(n-p)) := by
  rw [Fin.sum_univ_three, Fintype.card_fin]
  have h0 : schubertTripleHeadIndices hp A B C 0 = schubertLabelSlots hp (schubertLabelDual hp A) := rfl
  have h1 : schubertTripleHeadIndices hp A B C 1 = schubertLabelSlots hp (schubertLabelDual hp B) := rfl
  have h2 : schubertTripleHeadIndices hp A B C 2 = schubertLabelSlots hp C := rfl
  simp only [h0, h1, h2, pi_schubertLabelSlots]
  have hA := card_schubertLabel_add_dual hp A
  have hB := card_schubertLabel_add_dual hp B
  omega

private def orderedSplit_label (hp : p ≤ n) (A : SchubertLabel n p) : Fin p ⊕ Fin (n-p) ≃ Fin n :=
  orderedSplit (schubertLabelSlots hp A) p (n-p) (card_schubertLabelSlots hp A) (by
    rw [Finset.card_compl, Fintype.card_fin, card_schubertLabelSlots])

private theorem selectedSpectralSlots_orderedSplit_label (hp : p ≤ n) (A : SchubertLabel n p) :
    selectedSpectralSlots (orderedSplit_label hp A) = schubertLabelSlots hp A :=
  selectedSpectralSlots_orderedSplit _ _ _

theorem headFlagIntersectionNumber_schubertTriple (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hDeg : C.val.card = A.val.card + B.val.card) :
    headFlagIntersectionNumber (schubertTripleHeadIndices hp A B C) (card_schubertTripleHeadIndices hp A B C)
      hp (schubertTripleHeadIndices_degree_bound hp A B C hDeg) = schubertIntersectionNumber hp A B C := by
  let eA := orderedSplit_label hp A
  let eB := orderedSplit_label hp B
  let eC := orderedSplit_label hp C
  have hSel (X : SchubertLabel n p) : selectedSpectralSlots (orderedSplit_label hp X) = schubertLabelSlots hp X :=
    selectedSpectralSlots_orderedSplit_label hp X
  have hIdx : hornHeadFlagIndices eA eB eC = schubertTripleHeadIndices hp A B C := by
    funext j
    fin_cases j <;> simp [hornHeadFlagIndices, schubertTripleHeadIndices, eA, eB, eC, hSel]
  have hDegree : (pi (selectedSpectralSlots eC)).card =
      (pi (selectedSpectralSlots eA)).card + (pi (selectedSpectralSlots eB)).card := by
    simpa only [eA, eB, eC, hSel, pi_schubertLabelSlots] using hDeg
  have hCount := headFlagIntersectionNumber_hornIndices hp eA eB eC
    (strictMono_orderedSplit_inl _ _ _) (strictMono_orderedSplit_inl _ _ _) (strictMono_orderedSplit_inl _ _ _) hDegree
  rw [headFlagIntersectionNumber_congr hIdx _ (card_schubertTripleHeadIndices hp A B C) hp _
    (schubertTripleHeadIndices_degree_bound hp A B C hDeg)] at hCount
  have hIndex (X : SchubertLabel n p) :
      piRectangleEquiv hp ⟨selectedSpectralSlots (orderedSplit_label hp X), card_selectedSpectralSlots _⟩ = X := by
    apply Subtype.ext
    simp only [piRectangleEquiv_apply, hSel, pi_schubertLabelSlots]
  simpa only [eA, eB, eC, hIndex] using hCount

private theorem schubertIntersectionNumber_eq_of_triple_reindex (hp : p ≤ n)
    (A B C A' B' C' : SchubertLabel n p) (e : Equiv.Perm (Fin 3))
    (hD : C.val.card = A.val.card + B.val.card) (hD' : C'.val.card = A'.val.card + B'.val.card)
    (hIdx : schubertTripleHeadIndices hp A B C ∘ e = schubertTripleHeadIndices hp A' B' C') :
    schubertIntersectionNumber hp A B C = schubertIntersectionNumber hp A' B' C' := by
  rw [← headFlagIntersectionNumber_schubertTriple hp A B C hD,
    ← headFlagIntersectionNumber_schubertTriple hp A' B' C' hD']
  have hBound : p*(n-p) + ∑ j, (pi ((schubertTripleHeadIndices hp A B C ∘ e) j)).card ≤
      Fintype.card (Fin 3) * (p*(n-p)) := by
    rw [hIdx]
    exact schubertTripleHeadIndices_degree_bound hp A' B' C' hD'
  exact (headFlagIntersectionNumber_reindex _ e _ hp _ hBound).trans
    (headFlagIntersectionNumber_congr hIdx _ _ hp hBound _)

/-- The two inputs may be exchanged in the actual geometric count. -/
theorem schubertIntersectionNumber_comm (hp : p ≤ n) (A B C : SchubertLabel n p) :
    schubertIntersectionNumber hp A B C = schubertIntersectionNumber hp B A C := by
  by_cases hD : C.val.card = A.val.card + B.val.card
  · apply schubertIntersectionNumber_eq_of_triple_reindex hp A B C B A C (Equiv.swap 0 1) hD (by omega)
    funext j
    fin_cases j <;> simp [schubertTripleHeadIndices, Equiv.swap_apply_def]
  · rw [schubertIntersectionNumber_eq_zero_of_card_ne hp A B C hD,
      schubertIntersectionNumber_eq_zero_of_card_ne hp B A C (by omega)]

/-- Permuting head flags exchanges the second input with the dual output. -/
theorem schubertIntersectionNumber_dual (hp : p ≤ n) (A B C : SchubertLabel n p) :
    schubertIntersectionNumber hp A B C =
      schubertIntersectionNumber hp A (schubertLabelDual hp C) (schubertLabelDual hp B) := by
  have hB := card_schubertLabel_add_dual hp B
  have hC := card_schubertLabel_add_dual hp C
  by_cases hD : C.val.card = A.val.card + B.val.card
  · apply schubertIntersectionNumber_eq_of_triple_reindex hp A B C A _ _ (Equiv.swap 1 2) hD (by omega)
    funext j
    fin_cases j <;> simp [schubertTripleHeadIndices, Equiv.swap_apply_def]
  · rw [schubertIntersectionNumber_eq_zero_of_card_ne hp A B C hD,
      schubertIntersectionNumber_eq_zero_of_card_ne hp A _ _ (by omega)]

end QtSelection.LR.Horn
