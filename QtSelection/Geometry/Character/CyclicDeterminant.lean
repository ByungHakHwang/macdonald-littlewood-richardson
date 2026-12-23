import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Determinants of cycle permutation matrices

In the determinant expansion of `1 - zP` for a cyclic permutation matrix, the
only terms that can contribute use either all diagonal entries or all entries
from the cycle.
-/

namespace QtSelection.Geometry

open Equiv Equiv.Perm Finset Matrix

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

omit [Fintype α] in
private theorem sub_smul_permMatrix_apply (σ : Equiv.Perm α) (z : R) (i j : α) :
    ((1 : Matrix α α R) - z • σ.permMatrix R) i j =
      (if i = j then 1 else 0) - z * (if σ i = j then 1 else 0) := by
  simp [Matrix.one_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private theorem supported_perm_eq_one_or_cycle {σ : Equiv.Perm α} (hσ : σ.IsCycle)
    (hmove : ∀ i, σ i ≠ i) (τ : Equiv.Perm α) (hτ : ∀ i, τ i = i ∨ τ i = σ i) :
    τ = 1 ∨ τ = σ := by
  by_cases he : τ = 1
  · exact Or.inl he
  · right
    obtain ⟨i, hi⟩ : ∃ i, τ i ≠ i := by
      by_contra! h
      exact he (Equiv.ext h)
    have hσi : τ i = σ i := (hτ i).resolve_left hi
    have hstep (x : α) (hx : τ x = σ x) : τ (σ x) = σ (σ x) := by
      apply (hτ (σ x)).resolve_left
      intro hf
      exact hmove x (τ.injective (hf.trans hx.symm))
    have hprop (k : ℕ) : τ ((σ ^ k) i) = σ ((σ ^ k) i) := by
      induction k with
      | zero => simpa using hσi
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hstep _ ih
    ext j
    obtain ⟨k, rfl⟩ := hσ.exists_pow_eq (hmove i) (hmove j)
    exact hprop k

/-- For a cycle moving every index, the determinant of the identity minus (z)
times its permutation matrix is (1-z^n). -/
theorem det_one_sub_smul_permMatrix_of_cycle {σ : Equiv.Perm α} (hσ : σ.IsCycle)
    (hsupp : σ.support = Finset.univ) (z : R) :
    ((1 : Matrix α α R) - z • σ.permMatrix R).det = 1 - z ^ Fintype.card α := by
  let M : Matrix α α R := 1 - z • σ.permMatrix R
  have hmove (i : α) : σ i ≠ i := mem_support.mp (hsupp ▸ Finset.mem_univ i)
  have hdiag (i : α) : M i i = 1 := by
    simp [M, hmove i]
  have hcycle (i : α) : M i (σ i) = -z := by
    simp [M, (hmove i).symm]
  have hzero (τ : Equiv.Perm α) (ht : τ ∉ ({1, σ} : Finset (Equiv.Perm α))) :
      ∏ i, M i (τ i) = 0 := by
    have hnot : ¬ ∀ i, τ i = i ∨ τ i = σ i := by
      intro h
      exact ht (by simpa using supported_perm_eq_one_or_cycle hσ hmove τ h)
    push Not at hnot
    obtain ⟨i, hi, hi'⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [M, hi.symm, hi'.symm])
  have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = -(-1 : R) ^ Fintype.card α := by
    simp [hσ.sign, hsupp]
  change M.det = _
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  change (∑ τ : Equiv.Perm α, ((Equiv.Perm.sign τ : ℤ) : R) * ∏ i, M i (τ i)) = _
  rw [← Finset.sum_subset (Finset.subset_univ ({1, σ} : Finset (Equiv.Perm α)))
    (fun τ _ hτ => by rw [hzero τ hτ, mul_zero])]
  rw [Finset.sum_pair hσ.ne_one.symm]
  simp only [Equiv.Perm.one_apply, hdiag, Finset.prod_const, Finset.card_univ, one_pow,
    map_one, Units.val_one, Int.cast_one, one_mul, hcycle, hsign, neg_mul, ← mul_pow,
    neg_neg, one_mul, sub_eq_add_neg]

/-- A cycle on the whole nonempty index type includes the one-point cycle. -/
theorem det_one_sub_smul_permMatrix_of_cycleOn {σ : Equiv.Perm α} [Nonempty α]
    (hσ : σ.IsCycleOn Set.univ) (z : R) :
    ((1 : Matrix α α R) - z • σ.permMatrix R).det = 1 - z ^ Fintype.card α := by
  classical
  rcases subsingleton_or_nontrivial α with h | h
  · let x : α := Classical.choice ‹Nonempty α›
    have hσ' : σ = 1 := Subsingleton.elim _ _
    let _ : Unique α := ⟨⟨x⟩, fun y => Subsingleton.elim y x⟩
    have hc : Fintype.card α = 1 := Fintype.card_unique
    rw [hσ', Matrix.permMatrix_one, Matrix.det_eq_elem_of_subsingleton _ x, hc]
    simp
  · have hs : (Set.univ : Set α).Nontrivial := Set.nontrivial_univ
    have hm i := hσ.apply_ne hs (Set.mem_univ i)
    have hc : σ.IsCycle := by
      let x : α := Classical.choice ‹Nonempty α›
      exact ⟨x, hm x, fun y _ => hσ.2 (Set.mem_univ x) (Set.mem_univ y)⟩
    refine det_one_sub_smul_permMatrix_of_cycle hc ?_ z
    exact Finset.eq_univ_iff_forall.mpr fun i => mem_support.mpr (hm i)

open scoped Classical in
/-- The determinant factors over the actual cycle orbits of an arbitrary permutation.
Singleton orbits contribute (1-z). -/
theorem det_one_sub_smul_permMatrix_cycleOrbits (σ : Equiv.Perm α) (z : R) :
    ((1 : Matrix α α R) - z • σ.permMatrix R).det =
      ∏ c ∈ Finset.univ.image (Quotient.mk (SameCycle.setoid σ)),
        (1 - z ^ (Finset.univ.filter fun i => Quotient.mk (SameCycle.setoid σ) i = c).card) := by
  classical
  let b : α → Quotient (SameCycle.setoid σ) := Quotient.mk _
  let M : Matrix α α R := 1 - z • σ.permMatrix R
  let _ : DecidableEq (Quotient (SameCycle.setoid σ)) := inferInstance
  let _ : Fintype (Quotient (SameCycle.setoid σ)) :=
    Fintype.ofSurjective b Quotient.mk_surjective
  let _ : LinearOrder (Quotient (SameCycle.setoid σ)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hb (i : α) : b (σ i) = b i := by
    apply Quotient.sound
    exact (show σ.SameCycle i (σ i) from SameCycle.rfl.apply_right).symm
  have hblock : M.BlockTriangular b := by
    intro i j hlt
    have hij : i ≠ j := fun he => (ne_of_lt hlt) (congrArg b he.symm)
    have hσij : σ i ≠ j := fun he => (ne_of_lt hlt) ((congrArg b he).symm.trans (hb i))
    simp only [M, sub_smul_permMatrix_apply, ite_eq_right hij, ite_eq_right hσij, mul_zero, sub_zero]
  change M.det = ∏ c ∈ Finset.univ.image b,
    (1 - z ^ (Finset.univ.filter fun i => b i = c).card)
  rw [hblock.det]
  apply Finset.prod_congr rfl
  intro c hc
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
  have : Nonempty {i // b i = c} := ⟨⟨i, hi⟩⟩
  have hp : σ.IsCycleOn {i | b i = c} :=
    ⟨σ.bijOn fun i => by change b (σ i) = c ↔ b i = c; rw [hb],
      fun _ hx _ hy => Quotient.exact (hx.trans hy.symm)⟩
  let τ : Equiv.Perm {i // b i = c} := σ.subtypePerm fun _ => hp.apply_mem_iff
  have hτ : τ.IsCycleOn Set.univ := hp.subtypePerm
  have hmatrix : M.toSquareBlock b c =
      (1 : Matrix {i // b i = c} {i // b i = c} R) - z • τ.permMatrix R := by
    ext i j
    change M i.val j.val = _
    simp only [M, sub_smul_permMatrix_apply]
    have hd : i.val = j.val ↔ i = j := ⟨Subtype.ext, congrArg Subtype.val⟩
    have ht : σ i.val = j.val ↔ τ i = j := by
      have he : (τ i).val = σ i.val := rfl
      simpa only [he] using
        (show (τ i).val = j.val ↔ τ i = j from ⟨Subtype.ext, congrArg Subtype.val⟩)
    simp only [hd, ht]
  rw [hmatrix, det_one_sub_smul_permMatrix_of_cycleOn hτ, Fintype.card_subtype]

/-- The cycle determinant factorization in terms of the associated partition. The partition
retains the singleton orbits, so it can be used directly in power-sum character formulas. -/
theorem det_one_sub_smul_permMatrix_partition (σ : Equiv.Perm α) (z : R) :
    ((1 : Matrix α α R) - z • σ.permMatrix R).det =
      (σ.partition.parts.map fun r => 1 - z ^ r).prod := by
  classical
  let b : α → Quotient (SameCycle.setoid σ) := Quotient.mk _
  let size (c : Quotient (SameCycle.setoid σ)) :=
    (Finset.univ.filter fun i => b i = c).card
  let moving := σ.support.image b
  let fixed := σ.supportᶜ.image b
  have hunion : Finset.univ.image b = moving ∪ fixed := by
    change Finset.univ.image b = σ.support.image b ∪ σ.supportᶜ.image b
    rw [← Finset.image_union, Finset.union_compl]
  have hdisj : Disjoint moving fixed := by
    apply Finset.disjoint_left.mpr
    intro c hcm hcf
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp hcm
    obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hcf
    have hyfix : σ y = y := notMem_support.mp (Finset.mem_compl.mp hy)
    have hs : σ.SameCycle y x := Quotient.exact (hyc.trans hxc.symm)
    obtain rfl := hs.eq_of_left hyfix
    exact (mem_support.mp hx) hyfix
  let orbitPermutation : Quotient (SameCycle.setoid σ) → Equiv.Perm α :=
    Quotient.lift (σ.cycleOf) fun _ _ h => SameCycle.cycleOf_eq h
  have horbit (i : α) : orbitPermutation (b i) = σ.cycleOf i := rfl
  have hmoving : ∏ c ∈ moving, (1 - z ^ size c) =
      (σ.cycleType.map fun r => 1 - z ^ r).prod := by
    rw [Equiv.Perm.cycleType_def, Multiset.map_map]
    change (∏ c ∈ moving, (1 - z ^ size c)) =
      ∏ τ ∈ σ.cycleFactorsFinset, (1 - z ^ τ.support.card)
    refine Finset.prod_bij (fun c _ => orbitPermutation c) ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      rw [horbit]
      exact cycleOf_mem_cycleFactorsFinset_iff.mpr hi
    · intro c hc d hd he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      rw [horbit, horbit] at he
      exact Quotient.sound ((sameCycle_iff_cycleOf_eq_of_mem_support hi hj).mpr he)
    · intro τ hτ
      obtain ⟨i, hi⟩ := (mem_cycleFactorsFinset_iff.mp hτ).1.nonempty_support
      exact ⟨b i, Finset.mem_image.mpr ⟨i, mem_cycleFactorsFinset_support_le hτ hi, rfl⟩,
        (horbit i).trans (cycle_is_cycleOf hi hτ).symm⟩
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      have hfiber : (Finset.univ.filter fun j => b j = b i) = (σ.cycleOf i).support := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_support_cycleOf_iff' (mem_support.mp hi)]
        exact ⟨fun h => (show σ.SameCycle j i from Quotient.exact h).symm,
          fun h => Quotient.sound h.symm⟩
      rw [horbit]
      change (1 - z ^ (Finset.univ.filter fun j => b j = b i).card) = _
      rw [hfiber]
  have hfixed : ∏ c ∈ fixed, (1 - z ^ size c) = (1 - z) ^ (Fintype.card α - σ.support.card) := by
    have hsize (c) (hc : c ∈ fixed) : size c = 1 := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      have hif : σ i = i := notMem_support.mp (Finset.mem_compl.mp hi)
      have hsingle : (Finset.univ.filter fun j => b j = b i) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => (show σ.SameCycle j i from Quotient.exact h).eq_of_right hif,
          fun h => congrArg b h⟩
      change (Finset.univ.filter fun j => b j = b i).card = 1
      rw [hsingle, Finset.card_singleton]
    have hcard : fixed.card = Fintype.card α - σ.support.card := by
      have hinj : Set.InjOn b (↑σ.supportᶜ : Set α) := by
        intro i hi j _ hj
        exact (show σ.SameCycle i j from Quotient.exact hj).eq_of_left
          (notMem_support.mp (Finset.mem_compl.mp hi))
      calc
        fixed.card = (σ.supportᶜ : Finset α).card := Finset.card_image_iff.mpr hinj
        _ = Fintype.card α - σ.support.card := Finset.card_compl σ.support
    calc
      _ = ∏ _c ∈ fixed, (1 - z) :=
        Finset.prod_congr rfl fun c hc => by rw [hsize c hc, pow_one]
      _ = _ := by rw [Finset.prod_const, hcard]
  calc
    _ = ∏ c ∈ Finset.univ.image b, (1 - z ^ size c) :=
      det_one_sub_smul_permMatrix_cycleOrbits σ z
    _ = (σ.cycleType.map fun r => 1 - z ^ r).prod *
        (1 - z) ^ (Fintype.card α - σ.support.card) := by
      rw [hunion, Finset.prod_union hdisj, hmoving, hfixed]
    _ = _ := by
      rw [Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.prod_replicate, pow_one]

end QtSelection.Geometry
