import QtSelection.LR.Horn.Spectra.GeometricHornIndices

/-! # Ordered block equivalences for spectral index sets -/

noncomputable section

namespace QtSelection.LR.Horn

/-- Enumerate a finite set and its complement in increasing order in the two blocks. -/
def orderedSplit {n : ℕ} (S : Finset (Fin n)) (p q : ℕ)
    (hp : S.card = p) (hq : Sᶜ.card = q) : Fin p ⊕ Fin q ≃ Fin n :=
  (Equiv.sumCongr (S.orderIsoOfFin hp).toEquiv ((Sᶜ.orderIsoOfFin hq).toEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans (Equiv.sumCompl fun i ↦ i ∈ S)

@[simp] theorem orderedSplit_inl {n : ℕ} (S : Finset (Fin n)) {p q : ℕ}
    (hp : S.card = p) (hq : Sᶜ.card = q) (i : Fin p) :
    orderedSplit S p q hp hq (.inl i) = S.orderEmbOfFin hp i := rfl

@[simp] theorem selectedSpectralSlots_orderedSplit {n : ℕ} (S : Finset (Fin n)) {p q : ℕ}
    (hp : S.card = p) (hq : Sᶜ.card = q) :
    selectedSpectralSlots (orderedSplit S p q hp hq) = S := by
  ext k
  rw [mem_selectedSpectralSlots]
  simp only [orderedSplit_inl]
  constructor
  · rintro ⟨i, rfl⟩
    exact S.orderEmbOfFin_mem hp i
  · intro hk
    let u := (S.orderIsoOfFin hp).toEquiv
    exact ⟨u.symm ⟨k, hk⟩, congrArg Subtype.val (u.apply_symm_apply ⟨k, hk⟩)⟩

theorem strictMono_orderedSplit_inl {n : ℕ} (S : Finset (Fin n)) {p q : ℕ}
    (hp : S.card = p) (hq : Sᶜ.card = q) :
    StrictMono (fun i ↦ orderedSplit S p q hp hq (.inl i)) :=
  (S.orderEmbOfFin hp).strictMono

end QtSelection.LR.Horn
