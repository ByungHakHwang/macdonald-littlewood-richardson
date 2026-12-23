import QtSelection.LR.Horn.Spectra.GeometricHornSingleton

/-!
# Exact geometric Horn inequalities of size one

If the Weyl bound on the three singleton positions fails, one can
choose the three inverse frames so that every coordinate is excluded
by some flag condition.
-/

noncomputable section

namespace QtSelection.LR.Horn

/-- A geometric Horn test with singleton index sets has the Weyl
index bound. -/
theorem GeometricHornIndices.add_le_of_singletons {n : ℕ} {i j k : Fin n}
    (h : GeometricHornIndices {i} {j} {k}) : i.val + j.val ≤ k.val := by
  obtain ⟨p, q, eA, eB, eC, _, _, _, _, _, hI, hJ, hK, hAll⟩ := h
  have hp : p = 1 := by
    rw [← card_selectedSpectralSlots eC, ← hK, Finset.card_singleton]
  subst p
  have hi : eA (.inl 0) = i := by
    have hm := (mem_selectedSpectralSlots eA _).mpr ⟨0, rfl⟩
    rwa [← hI, Finset.mem_singleton] at hm
  have hj : eB (.inl 0) = j := by
    have hm := (mem_selectedSpectralSlots eB _).mpr ⟨0, rfl⟩
    rwa [← hJ, Finset.mem_singleton] at hm
  have hk : eC (.inl 0) = k := by
    have hm := (mem_selectedSpectralSlots eC _).mpr ⟨0, rfl⟩
    rwa [← hK, Finset.mem_singleton] at hm
  by_contra! hWeyl
  let V := Fin n → ℂ
  let f : V →ₗ[ℂ] V := LinearMap.pi fun b : Fin n ↦
    if hb : i.val + b.val < n then LinearMap.proj ⟨i.val + b.val, hb⟩ else 0
  obtain ⟨W, hW, hFlags⟩ := hAll ![LinearMap.id, f, LinearMap.id]
  have hLe (X : Submodule ℂ V) (hd : 1 ≤ Module.finrank ℂ ↥(W ⊓ X)) : W ≤ X :=
    inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left (hW ▸ hd))
  have hA := hFlags 0 0
  change 1 ≤ Module.finrank ℂ ↥(W ⊓
    (flagCoordinateSubspace (Finset.Ici (eA (.inl 0)))).comap LinearMap.id) at hA
  rw [hi, Submodule.comap_id] at hA
  have hB := hFlags 1 0
  change 1 ≤ Module.finrank ℂ ↥(W ⊓
    (flagCoordinateSubspace (Finset.Ici (eB (.inl 0)))).comap f) at hB
  rw [hj] at hB
  have hC := hFlags 2 0
  change 1 ≤ Module.finrank ℂ ↥(W ⊓
    (flagCoordinateSubspace (Finset.Iic (eC (.inl 0)))).comap LinearMap.id) at hC
  rw [hk, Submodule.comap_id] at hC
  have hPos : 0 < Module.finrank ℂ W := hW.symm ▸ Nat.one_pos
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
  apply hx (Subtype.ext ?_)
  funext b
  have hXA : ∀ c ∉ Finset.Ici i, (x : V) c = 0 :=
    (mem_flagCoordinateSubspace _ _).mp (hLe _ hA x.property)
  have hXB : ∀ c ∉ Finset.Ici j, f (x : V) c = 0 :=
    (mem_flagCoordinateSubspace _ _).mp (hLe _ hB x.property)
  have hXC : ∀ c ∉ Finset.Iic k, (x : V) c = 0 :=
    (mem_flagCoordinateSubspace _ _).mp (hLe _ hC x.property)
  by_cases hb : b < i
  · exact hXA b (fun hm ↦ hb.not_ge (Finset.mem_Ici.mp hm))
  by_cases hkb : k < b
  · exact hXC b (fun hm ↦ hkb.not_ge (Finset.mem_Iic.mp hm))
  let c : Fin n := ⟨b.val - i.val, (Nat.sub_le _ _).trans_lt b.isLt⟩
  have hc : i.val + c.val = b.val := by
    change i.val + (b.val - i.val) = b.val
    omega
  have hcj : c < j := by
    change b.val - i.val < j.val
    omega
  have he := hXB c (fun hm ↦ hcj.not_ge (Finset.mem_Ici.mp hm))
  have hf : f (x : V) c = (x : V) b := by
    have hcn : i.val + c.val < n := hc.symm ▸ b.isLt
    have hc' : (⟨i.val + c.val, hcn⟩ : Fin n) = b := Fin.ext hc
    change ((if hh : i.val + c.val < n then
      (LinearMap.proj (⟨i.val + c.val, hh⟩ : Fin n) : V →ₗ[ℂ] ℂ) else 0) (x : V)) = (x : V) b
    rw [dite_eq_left hcn, LinearMap.proj_apply, hc']
  exact hf.symm.trans he

/-- The Weyl bound characterizes the geometric singleton tests. -/
theorem geometricHornIndices_singleton_iff {n : ℕ} {i j k : Fin n} (hn : 1 < n) :
    GeometricHornIndices {i} {j} {k} ↔ i.val + j.val ≤ k.val :=
  ⟨GeometricHornIndices.add_le_of_singletons, geometricHornIndices_singleton_of_add_le hn i j k⟩

end QtSelection.LR.Horn
