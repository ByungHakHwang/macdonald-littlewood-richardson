import QtSelection.LR.Horn.Spectra.SchubertPieriInitialRowOrder
import QtSelection.LR.Horn.Spectra.SchubertPieriPivotGaps

/-!
# Omitted row coordinates for the hard first branch

For a shift of the first pivot, the deleted interval is precisely the
set of entries between that pivot and its hard successor. The old
unchanged pivots complete the omitted rows.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p d m q : ℕ}

/-- The first hard shift supplies an ordering of all its omitted rows
with the upper rows aligned to unchanged pivots and the lower rows
aligned to the gap variables of its single changed column. -/
theorem exists_initialHardPieriRowCoordinates
    (a b : Fin p → Fin n) (ha : StrictAnti a)
    (j : Fin p) (hj : j.val = 0)
    (hShift : (b j).val = (a j).val+d) (hd : 0 < d)
    (hSame : ∀ i ≠ j, b i = a i)
    (O : Finset (Fin n)) (hO : ∀ i : Fin n, i ∈ O ↔ a j < i ∧ i < b j)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ i ∈ ((Finset.univ.image a) ∪ O).map Fin.revPerm.toEmbedding ↔ i ∉ spectralPrefix n q)
    (c : Fin m ⊕ Unit ≃ Fin p) (hc : c (.inr ()) = j) :
    let s := fun i ↦ (a i).rev
    let t := fun i ↦ (b i).rev
    ∃ (ρ : Fin d ≃ PieriPivotGap s t) (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n q),
      (∀ i, σ (e (.inl i)).val = t (c (.inl i))) ∧
      (∀ i, (ρ i).val.1 = c (.inr ())) ∧
      ∀ i, (ρ i).val.2 = σ (e (.inr i)).val := by
  dsimp only
  let s (i : Fin p) := (a i).rev
  let t (i : Fin p) := (b i).rev
  let I := PieriPivotGap s t
  let D := ((Finset.univ.image a) ∪ O).map Fin.revPerm.toEmbedding
  have hs : StrictMono s := fun i k h ↦ Fin.rev_lt_rev.mpr (ha h)
  have hLt : t j < s j := Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (by omega))
  have hSt (i : Fin p) (hi : i ≠ j) : t i = s i := congrArg Fin.rev (hSame i hi)
  have hCard : Fintype.card I = d := by
    rw [card_pieriPivotGap,Finset.sum_eq_single j]
    · change (a j).rev.val-(b j).rev.val = d
      simp only [Fin.val_rev]
      omega
    · intro i _ hi
      rw [hSt i hi,Nat.sub_self]
    · simp
  let ρ := (Fintype.equivFinOfCardEq hCard).symm
  have hCol (u : I) : u.val.1 = j := by
    by_contra hn
    have h := u.property
    change t u.val.1 < u.val.2 ∧ u.val.2 ≤ s u.val.1 at h
    rw [hSt _ hn] at h
    exact h.1.not_ge h.2
  let fRaw (u : Fin m ⊕ Fin d) := Sum.elim (fun i ↦ s (c (.inl i))) (fun v ↦ (ρ v).val.2) u
  have hC (i : Fin m) : c (.inl i) ≠ j := by
    intro h
    have he : (Sum.inl i : Fin m ⊕ Unit) = .inr () := c.injective (h.trans hc.symm)
    cases he
  have hF (u : Fin m ⊕ Fin d) : fRaw u ∈ D := by
    rcases u with i | k
    · exact Finset.mem_map.mpr ⟨a (c (.inl i)),Finset.mem_union_left O
        (Finset.mem_image_of_mem a (Finset.mem_univ _)),rfl⟩
    · let v := (ρ k).val.2
      have hv : t j < v ∧ v ≤ s j := by
        have h := (ρ k).property
        change t (ρ k).val.1 < v ∧ v ≤ s (ρ k).val.1 at h
        rwa [hCol (ρ k)] at h
      have hRev : a j ≤ v.rev ∧ v.rev < b j := by
        have h1 : (s j).rev ≤ v.rev := Fin.rev_le_rev.mpr hv.2
        have h2 : v.rev < (t j).rev := Fin.rev_lt_rev.mpr hv.1
        simpa only [s,t,Fin.rev_rev] using And.intro h1 h2
      have hm : v.rev ∈ Finset.univ.image a ∪ O := by
        rcases hRev.1.lt_or_eq with hh | hh
        · exact Finset.mem_union_right _ ((hO _).mpr ⟨hh,hRev.2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hh⟩)
      exact Finset.mem_map.mpr ⟨v.rev,hm,Fin.rev_rev v⟩
  let f (u : Fin m ⊕ Fin d) : D := ⟨fRaw u,hF u⟩
  have hBefore (i : Fin m) (k : Fin d) : (ρ k).val.2 < s (c (.inl i)) := by
    have hNe := hC i
    have hi : j < c (.inl i) := by
      change j.val < (c (.inl i)).val
      rw [hj]
      exact Nat.pos_of_ne_zero (fun h ↦ hNe (Fin.ext (h.trans hj.symm)))
    have hv := (ρ k).property.2
    change (ρ k).val.2 ≤ s (ρ k).val.1 at hv
    rw [hCol (ρ k)] at hv
    exact hv.trans_lt (hs hi)
  have hInj : Function.Injective f := by
    intro u v h
    have he : fRaw u = fRaw v := congrArg Subtype.val h
    rcases u with i | k <;> rcases v with i' | k'
    · exact congrArg Sum.inl (Sum.inl.inj (c.injective (hs.injective he)))
    · exact ((hBefore i k').ne he.symm).elim
    · exact ((hBefore i' k).ne he).elim
    · apply congrArg Sum.inr
      apply ρ.injective
      apply Subtype.ext
      exact Prod.ext ((hCol (ρ k)).trans (hCol (ρ k')).symm) he
  have hSurj : Function.Surjective f := by
    rintro ⟨v,hv⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
    rcases Finset.mem_union.mp hu with haU | hOU
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp haU
      by_cases hi : i = j
      · subst i
        let v : I := ⟨(j,s j),hLt,le_rfl⟩
        exact ⟨.inr (ρ.symm v),Subtype.ext (congrArg (fun w : I ↦ w.val.2) (ρ.apply_symm_apply v))⟩
      · obtain ⟨w,rfl⟩ := c.surjective i
        rcases w with i | ⟨⟩
        · exact ⟨.inl i,rfl⟩
        · exact (hi hc).elim
    · obtain ⟨huA,huB⟩ := (hO _).mp hOU
      let v : I := ⟨(j,u.rev),Fin.rev_lt_rev.mpr huB,Fin.rev_le_rev.mpr huA.le⟩
      exact ⟨.inr (ρ.symm v),Subtype.ext (congrArg (fun w : I ↦ w.val.2) (ρ.apply_symm_apply v))⟩
  let F := Equiv.ofBijective f ⟨hInj,hSurj⟩
  let e := initialPieriOmittedRows D σ hσ F
  refine ⟨ρ,e,fun i ↦ ?_,fun i ↦ (hCol (ρ i)).trans hc.symm,fun i ↦ ?_⟩
  · rw [initialPieriOmittedRows_apply]
    change s (c (.inl i)) = t (c (.inl i))
    exact (hSt _ (hC i)).symm
  · rw [initialPieriOmittedRows_apply]
    rfl

end QtSelection.LR.Horn
