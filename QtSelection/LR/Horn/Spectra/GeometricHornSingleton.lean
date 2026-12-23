import QtSelection.LR.Horn.Spectra.GeometricHornIndices

/-!
# Geometric Horn inequalities of size one

For arbitrary linear inverse frames, the codimension of the pullback
of a coordinate flag step is bounded by the number of excluded
coordinates. The Weyl index inequality makes the sum of the three
codimensions strictly smaller than the ambient dimension.
-/

noncomputable section

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ

private theorem finrank_comap_flagCoordinateSubspace_bound {n : ℕ}
    (s : Finset (Fin n)) (T : Vectors n →ₗ[ℂ] Vectors n) :
    n ≤ Module.finrank ℂ ((flagCoordinateSubspace s).comap T) + sᶜ.card := by
  let f : Vectors n →ₗ[ℂ] (↥(sᶜ : Finset (Fin n)) → ℂ) :=
    LinearMap.pi fun i : ↥(sᶜ : Finset (Fin n)) ↦ (LinearMap.proj i.val).comp T
  have hKer : f.ker = (flagCoordinateSubspace s).comap T := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, mem_flagCoordinateSubspace]
    constructor
    · intro h i hi
      exact congrFun h ⟨i, Finset.mem_compl.mpr hi⟩
    · intro h
      funext i
      exact h i.val (Finset.mem_compl.mp i.property)
  have hRange := Submodule.finrank_le f.range
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hKer, Module.finrank_fin_fun] at h
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRange
  omega

private theorem finrank_inf_add_bound {n : ℕ} (A B : Submodule ℂ (Vectors n)) :
    Module.finrank ℂ A + Module.finrank ℂ B ≤ n + Module.finrank ℂ ↥(A ⊓ B) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq A B]
  have h := Submodule.finrank_le (A ⊔ B)
  rw [Module.finrank_fin_fun] at h
  exact Nat.add_le_add_right h _

private def singletonSplit {n : ℕ} (hn : 0 < n) (i : Fin n) :
    Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
  let e : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega))
  e.trans (Equiv.swap (e (.inl 0)) i)

@[simp] private theorem singletonSplit_apply_inl {n : ℕ} (hn : 0 < n)
    (i : Fin n) (j : Fin 1) : singletonSplit hn i (.inl j) = i := by
  rw [Fin.eq_zero j]
  simp [singletonSplit]

private theorem selectedSpectralSlots_singletonSplit {n : ℕ} (hn : 0 < n) (i : Fin n) :
    selectedSpectralSlots (singletonSplit hn i) = {i} := by
  ext j
  rw [mem_selectedSpectralSlots, Finset.mem_singleton]
  simp only [singletonSplit_apply_inl, exists_const, eq_comm]

private theorem strictMono_fin_one {α : Type*} [Preorder α] (f : Fin 1 → α) :
    StrictMono f := by
  intro i j hij
  exact (hij.ne (Subsingleton.elim _ _)).elim

/-- Every proper size-one Weyl test has universal flag incidence. -/
theorem geometricHornIndices_singleton_of_add_le {n : ℕ} (hn : 1 < n)
    (i j k : Fin n) (hijk : i.val + j.val ≤ k.val) :
    GeometricHornIndices {i} {j} {k} := by
  let eA := singletonSplit (Nat.zero_lt_of_lt hn) i
  let eB := singletonSplit (Nat.zero_lt_of_lt hn) j
  let eC := singletonSplit (Nat.zero_lt_of_lt hn) k
  refine ⟨1, n - 1, eA, eB, eC, Nat.one_pos, by omega,
    strictMono_fin_one _, strictMono_fin_one _, strictMono_fin_one _,
    (selectedSpectralSlots_singletonSplit _ _).symm,
    (selectedSpectralSlots_singletonSplit _ _).symm,
    (selectedSpectralSlots_singletonSplit _ _).symm, ?_⟩
  intro T
  let A := (flagCoordinateSubspace (Finset.Ici i)).comap (T 0)
  let B := (flagCoordinateSubspace (Finset.Ici j)).comap (T 1)
  let C := (flagCoordinateSubspace (Finset.Iic k)).comap (T 2)
  have hA : n ≤ Module.finrank ℂ A + i.val := by
    have h := finrank_comap_flagCoordinateSubspace_bound (Finset.Ici i) (T 0)
    rw [Finset.card_compl, Fintype.card_fin, Fin.card_Ici] at h
    change n ≤ Module.finrank ℂ A + (n - (n - i.val)) at h
    omega
  have hB : n ≤ Module.finrank ℂ B + j.val := by
    have h := finrank_comap_flagCoordinateSubspace_bound (Finset.Ici j) (T 1)
    rw [Finset.card_compl, Fintype.card_fin, Fin.card_Ici] at h
    change n ≤ Module.finrank ℂ B + (n - (n - j.val)) at h
    omega
  have hC : k.val + 1 ≤ Module.finrank ℂ C := by
    have h := finrank_comap_flagCoordinateSubspace_bound (Finset.Iic k) (T 2)
    rw [Finset.card_compl, Fintype.card_fin, Fin.card_Iic] at h
    change n ≤ Module.finrank ℂ C + (n - (k.val + 1)) at h
    omega
  have hAB := finrank_inf_add_bound A B
  have hABC := finrank_inf_add_bound (A ⊓ B) C
  have hArith (a b c ab abc : ℕ) (ha : n ≤ a + i.val) (hb : n ≤ b + j.val)
      (hc : k.val + 1 ≤ c) (hab : a + b ≤ n + ab) (habc : ab + c ≤ n + abc) :
      0 < abc := by omega
  have hPos : 0 < Module.finrank ℂ ↥((A ⊓ B) ⊓ C) := hArith _ _ _ _ _ hA hB hC hAB hABC
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
  let L := ℂ ∙ (x : Vectors n)
  have hx' : (x : Vectors n) ≠ 0 := fun he ↦ hx (Subtype.ext he)
  have hL : Module.finrank ℂ L = 1 := finrank_span_singleton hx'
  have hLA : L ≤ A := (Submodule.span_singleton_le_iff_mem _ _).mpr x.property.1.1
  have hLB : L ≤ B := (Submodule.span_singleton_le_iff_mem _ _).mpr x.property.1.2
  have hLC : L ≤ C := (Submodule.span_singleton_le_iff_mem _ _).mpr x.property.2
  refine ⟨L, hL, ?_⟩
  intro f t
  rw [Fin.eq_zero t]
  fin_cases f
  · change 1 ≤ Module.finrank ℂ ↥(L ⊓ (flagCoordinateSubspace (Finset.Ici (eA (.inl 0)))).comap (T 0))
    rw [show eA (.inl 0) = i from singletonSplit_apply_inl _ _ _]
    change 1 ≤ Module.finrank ℂ ↥(L ⊓ A)
    rw [inf_eq_left.mpr hLA, hL]
  · change 1 ≤ Module.finrank ℂ ↥(L ⊓ (flagCoordinateSubspace (Finset.Ici (eB (.inl 0)))).comap (T 1))
    rw [show eB (.inl 0) = j from singletonSplit_apply_inl _ _ _]
    change 1 ≤ Module.finrank ℂ ↥(L ⊓ B)
    rw [inf_eq_left.mpr hLB, hL]
  · change 1 ≤ Module.finrank ℂ ↥(L ⊓ (flagCoordinateSubspace (Finset.Iic (eC (.inl 0)))).comap (T 2))
    rw [show eC (.inl 0) = k from singletonSplit_apply_inl _ _ _]
    change 1 ≤ Module.finrank ℂ ↥(L ⊓ C)
    rw [inf_eq_left.mpr hLC, hL]

/-- Geometric singleton comparison with the largest right eigenvalue. -/
theorem geometricHornIndices_singleton_zero_right {n : ℕ} [NeZero n] (hn : 1 < n) (k : Fin n) :
    GeometricHornIndices {k} {0} {k} :=
  geometricHornIndices_singleton_of_add_le hn k 0 k (by simp)

/-- Geometric singleton comparison with the largest left eigenvalue. -/
theorem geometricHornIndices_singleton_zero_left {n : ℕ} [NeZero n] (hn : 1 < n) (k : Fin n) :
    GeometricHornIndices {0} {k} {k} :=
  geometricHornIndices_singleton_of_add_le hn 0 k k (by simp)

end QtSelection.LR.Horn
