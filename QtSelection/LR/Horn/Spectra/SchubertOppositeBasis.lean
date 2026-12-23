import QtSelection.LR.Horn.Spectra.SchubertCoordinateSubspace
import QtSelection.LR.Horn.Spectra.KyFanPrefix

/-!
# A common basis for opposite complete flags

An increasing and decreasing complete flag in opposite position have
one-dimensional intersections at each consecutive pair of steps. The
chosen lines give a basis that identifies both flags with standard
coordinate flags.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {n : ℕ}

private theorem linearIndependent_of_mem_opposite_flags
    (F G : ℕ → Submodule ℂ E) (hF : Monotone F)
    (hOpp : ∀ a ≤ n, Disjoint (F a) (G a))
    (b : Fin n → E) (hb : ∀ i, b i ≠ 0)
    (hB : ∀ i, b i ∈ F (i.val+1) ∧ b i ∈ G i.val) : LinearIndependent ℂ b := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hZero i
  by_contra hi
  let I := Finset.univ.filter fun j ↦ g j ≠ 0
  have hI : I.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k := I.max' hI
  have hk : k ∈ I := Finset.max'_mem I hI
  have hkg : g k ≠ 0 := (Finset.mem_filter.mp hk).2
  have hRest : (∑ j ∈ Finset.univ.erase k, g j • b j) ∈ F k.val := by
    apply Submodule.sum_mem
    intro j hj
    by_cases hg : g j = 0
    · simp [hg]
    · have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hg⟩
      have hj_lt : j < k := lt_of_le_of_ne (Finset.le_max' I j hjI) (Finset.ne_of_mem_erase hj)
      exact (F k.val).smul_mem _ (hF (Nat.succ_le_of_lt hj_lt) (hB j).1)
  have hSplit := Finset.sum_erase_add Finset.univ (fun j ↦ g j • b j) (Finset.mem_univ k)
  rw [hZero] at hSplit
  have hgk : g k • b k ∈ F k.val := by
    rw [eq_neg_of_add_eq_zero_right hSplit]
    exact (F k.val).neg_mem hRest
  have hFk : b k ∈ F k.val := by
    simpa only [smul_smul, inv_mul_cancel₀ hkg, one_smul] using (F k.val).smul_mem (g k)⁻¹ hgk
  have heq := (hOpp k.val k.isLt.le).eq_bot
  exact hb k (show b k ∈ (⊥ : Submodule ℂ E) from heq ▸ (Submodule.mem_inf.mpr ⟨hFk, (hB k).2⟩))

/-- Two opposite complete flags have a common basis, with the `i`-th
basis vector in step `i+1` of the head flag and step `i` of the tail flag. -/
theorem exists_basis_mem_opposite_flags [FiniteDimensional ℂ E] (hDim : Module.finrank ℂ E = n)
    (F G : ℕ → Submodule ℂ E) (hF : Monotone F)
    (hFr : ∀ a ≤ n, Module.finrank ℂ (F a) = a)
    (hGr : ∀ a ≤ n, Module.finrank ℂ (G a) = n-a)
    (hOpp : ∀ a ≤ n, Disjoint (F a) (G a)) :
    ∃ b : Module.Basis (Fin n) ℂ E, ∀ i, b i ∈ F (i.val+1) ∧ b i ∈ G i.val := by
  classical
  have hLine (i : Fin n) : ∃ v : E, v ≠ 0 ∧ v ∈ F (i.val+1) ∧ v ∈ G i.val := by
    let P := F (i.val+1)
    let Q := G i.val
    have hSum := Submodule.finrank_sup_add_finrank_inf_eq P Q
    have hSup := Submodule.finrank_le (P ⊔ Q)
    have hP : Module.finrank ℂ P = i.val+1 := hFr _ (Nat.succ_le_of_lt i.isLt)
    have hQ : Module.finrank ℂ Q = n-i.val := hGr _ i.isLt.le
    rw [hDim] at hSup
    rw [hP, hQ] at hSum
    have hPos : 0 < Module.finrank ℂ ↥(P ⊓ Q) := by omega
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
    exact ⟨v, fun h ↦ hv (Subtype.ext h), v.property.1, v.property.2⟩
  choose b hb hB using hLine
  have hLI := linearIndependent_of_mem_opposite_flags F G hF hOpp b hb hB
  have hSpan : Submodule.span ℂ (Set.range b) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hLI, Fintype.card_fin, hDim]
  exact ⟨Module.Basis.mk hLI hSpan.ge, by simpa only [Module.Basis.coe_mk] using hB⟩

end QtSelection.LR.Horn
