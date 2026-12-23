import QtSelection.Geometry.Polygraph.OriginalTypeRelabel
import QtSelection.Geometry.Polygraph.RankTwoSplitPrefixCuts

/-!
# A rank-two extra coordinate cut with any chosen earlier labels
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

variable {κ : Type*} [DecidableEq κ]

/-- Split an index type into the earlier labels, the distinguished label, and the rest. -/
def splitAroundAdded (s : Finset κ) (t : κ) (ht : t ∉ s) :
    κ ≃ {i // i ∈ s} ⊕ (Unit ⊕ {i // i ∉ s ∧ i ≠ t}) where
  toFun i := if h : i ∈ s then .inl ⟨i, h⟩ else
    if h' : i = t then .inr (.inl ()) else .inr (.inr ⟨i, h, h'⟩)
  invFun
    | .inl i => i.val
    | .inr (.inl _) => t
    | .inr (.inr i) => i.val
  left_inv i := by
    by_cases hi : i ∈ s
    · simp [hi]
    · by_cases hti : i = t <;> simp [hi, hti, ht]
  right_inv i := by
    rcases i with i | (u | i)
    · simp [i.property]
    · cases u
      simp [ht]
    · simp [i.property.1, i.property.2]

@[simp]
theorem splitAroundAdded_mem (s : Finset κ) (t : κ) (ht : t ∉ s) (j : κ) (hj : j ∈ s) :
    splitAroundAdded s t ht j = Sum.inl ⟨j, hj⟩ := by
  simp [splitAroundAdded, hj]

@[simp]
theorem splitAroundAdded_at (s : Finset κ) (t : κ) (ht : t ∉ s) :
    splitAroundAdded s t ht t = Sum.inr (Sum.inl ()) := by
  simp [splitAroundAdded, ht]

private theorem map_splitAroundAdded_earlier (s : Finset κ) (t : κ) (ht : t ∉ s) :
    s.map (splitAroundAdded s t ht).toEmbedding =
      prefixFromLeft {i // i ∈ s} (Unit ⊕ {i // i ∉ s ∧ i ≠ t}) := by
  ext a
  constructor
  · intro ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
    rw [Equiv.toEmbedding_apply, splitAroundAdded_mem s t ht j hj]
    exact Finset.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
  · intro ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_map.mpr ⟨j.val, j.property, splitAroundAdded_mem s t ht j.val j.property⟩

variable (K : Type*) [Field K]

/-- The rank-two single-original arrangement stays radical after setting an
added horizontal coordinate outside the designated earlier labels to zero. -/
theorem singleOriginal_sup_added_isRadical (i : Fin 2) (s : Finset κ) (t : κ) (ht : t ∉ s) :
    (arrangementIdeal K (Fin 2) κ 1 {i} s ⊔
      Ideal.span {additionalCoordinate K (Fin 2) κ (t, false)}).IsRadical := by
  let κ₀ := {j : κ // j ∈ s}
  let κ₁ := {j : κ // j ∉ s ∧ j ≠ t}
  let d : κ ≃ κ₀ ⊕ (Unit ⊕ κ₁) := splitAroundAdded s t ht
  let e : Fin 2 ≃ Fin 2 := Equiv.swap i 0
  let E := polygraphRelabelEquiv K κ e d
  have hOriginal : ({i} : Finset (Fin 2)).map e.toEmbedding = {0} := by
    simp [e, Equiv.swap_apply_left]
  have hAdditional : s.map d.toEmbedding = prefixFromLeft κ₀ (Unit ⊕ κ₁) :=
    map_splitAroundAdded_earlier s t ht
  have hCoord : E (additionalCoordinate K (Fin 2) κ (t, false)) =
      splitDistinguishedAdded K κ₀ κ₁ := by
    change addedRelabelEquiv K (Fin 2) d
      (originalRelabelEquiv K κ e (additionalCoordinate K (Fin 2) κ (t, false))) = _
    rw [originalRelabelEquiv_additionalCoordinate, addedRelabelEquiv_additionalCoordinate]
    have hd : d t = Sum.inr (Sum.inl ()) := splitAroundAdded_at s t ht
    rw [hd]
    rfl
  let I : Ideal (CoordinateRing K (Fin 2) κ) := arrangementIdeal K (Fin 2) κ 1 {i} s ⊔
    Ideal.span {additionalCoordinate K (Fin 2) κ (t, false)}
  have hI : I.map E.toRingHom = arrangementIdeal K (Fin 2) (κ₀ ⊕ (Unit ⊕ κ₁)) 1 {0}
        (prefixFromLeft κ₀ (Unit ⊕ κ₁)) ⊔ Ideal.span {splitDistinguishedAdded K κ₀ κ₁} := by
    change (arrangementIdeal K (Fin 2) κ 1 {i} s ⊔
      Ideal.span {additionalCoordinate K (Fin 2) κ (t, false)}).map E.toRingHom = _
    rw [Ideal.map_sup, show (arrangementIdeal K (Fin 2) κ 1 {i} s).map E.toRingHom =
      arrangementIdeal K (Fin 2) (κ₀ ⊕ (Unit ⊕ κ₁)) 1 (({i} : Finset (Fin 2)).map e.toEmbedding)
        (s.map d.toEmbedding) from map_arrangementIdeal_polygraphRelabelEquiv K κ e d 1 {i} s,
      hOriginal, hAdditional, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun q ↦ _ ⊔ Ideal.span {q}) hCoord
  have hRad : (I.map E.toRingHom).IsRadical :=
    hI.symm ▸ splitSingleOriginal_sup_added_isRadical K κ₀ κ₁
  have hBack := hRad.comap E.toRingHom
  rw [Ideal.comap_map_of_bijective E.toRingHom E.bijective] at hBack
  exact hBack

end QtSelection.Geometry.Polygraph.RankTwo
