module

public import QtSelection.Algebra.IdealGrade
public import QtSelection.Algebra.IdealRegularCombination

/-!
# Regularity of generators at the grade bound
-/

public section

open CategoryTheory Ideal Pointwise RingTheory.Sequence

universe u

namespace QtSelection.Algebra

variable {R M : Type u} [CommRing R]
variable [IsLocalRing R] [IsNoetherianRing R]
variable [AddCommGroup M] [Module R M] [Module.Finite R M]

omit [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M] in
private theorem ideal_le_annihilator_quot_smul_top (J : Ideal R) :
    J ≤ Module.annihilator R (M ⧸ (J • (⊤ : Submodule R M))) := by
  intro y hy
  apply Module.mem_annihilator.mpr
  intro a
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ a
  change y • Submodule.Quotient.mk z = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hy Submodule.mem_top

private theorem isRegular_cons_of_add_mem_ofList {x y : R} {xs : List R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hxs : ∀ z ∈ xs, z ∈ IsLocalRing.maximalIdeal R)
    (hy : y ∈ ofList xs) (h : IsRegular M ((x + y) :: xs)) : IsRegular M (x :: xs) := by
  let Q := M ⧸ (ofList xs • (⊤ : Submodule R M))
  have perm (r : R) : (r :: xs).Perm (xs ++ [r]) := by
    change ([r] ++ xs).Perm (xs ++ [r])
    exact List.perm_append_comm
  have h' := IsLocalRing.isRegular_of_perm h (perm (x + y))
  obtain ⟨hxsReg, hlast⟩ := (isWeaklyRegular_append_iff M xs [x + y]).mp h'.1
  have hplus : IsSMulRegular Q (x + y) := (isWeaklyRegular_singleton_iff Q (x + y)).mp hlast
  have hzero : ∀ q : Q, y • q = 0 :=
    Module.mem_annihilator.mp (ideal_le_annihilator_quot_smul_top (M := M) (ofList xs) hy)
  have hRegX : IsSMulRegular Q x := by
    intro a b hEq
    apply hplus
    simpa only [add_smul, hzero, add_zero] using hEq
  have hw : IsWeaklyRegular M (xs ++ [x]) := (isWeaklyRegular_append_iff M xs [x]).mpr
    ⟨hxsReg, (isWeaklyRegular_singleton_iff Q x).mpr hRegX⟩
  let hm : Nontrivial M := h.nontrivial
  have hmemb : ∀ z ∈ xs ++ [x], z ∈ IsLocalRing.maximalIdeal R := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hxs z hz
    · simpa only [List.mem_singleton.mp hz] using hx
  exact IsLocalRing.isRegular_of_perm (IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal M hmemb hw)
    (perm x).symm

/-- An ordered list in a proper ideal is regular if its images generate the
ideal modulo the module annihilator and its length is at most the ideal grade. -/
theorem isRegular_of_length_le_idealDepth_of_le_sup_annihilator
    (K : Type u) [Field K] [Infinite K] [Algebra K R]
    [Nontrivial M] (I : Ideal R) (hI : I ≠ ⊤) (xs : List R)
    (hmem : ∀ r ∈ xs, r ∈ I) (hgen : I ≤ ofList xs ⊔ Module.annihilator R M)
    (hgrade : (xs.length : ℕ∞) ≤ I.depth (ModuleCat.of R M)) : IsRegular M xs := by
  induction xs generalizing M with
  | nil => exact IsRegular.nil R M
  | cons x xs ih =>
    have hIM := ideal_smul_top_lt_top_of_ne_top (M := M) hI
    have h1 : (1 : ℕ∞) ≤ ((x :: xs).length : ℕ∞) := by simp
    obtain ⟨r, hrI, hrr⟩ := exists_isSMulRegular_mem_of_one_le_idealDepth hIM (h1.trans hgrade)
    obtain ⟨t, ht, s, hs, hts⟩ := Submodule.mem_sup.mp (hgen hrI)
    have hsmul (z : M) : r • z = t • z := by
      rw [← hts, add_smul, Module.mem_annihilator.mp hs z, add_zero]
    have htreg : IsSMulRegular M t := by
      intro a b hab
      apply hrr
      simpa only [hsmul] using hab
    obtain ⟨y, hy, hzreg⟩ := exists_add_mem_ofList_isSMulRegular K M x xs ⟨t, ht, htreg⟩
    let z := x + y
    let Q := QuotSMulTop z M
    have hxI := hmem x List.mem_cons_self
    have hxs (a : R) (ha : a ∈ xs) : a ∈ I := hmem a (List.mem_cons_of_mem x ha)
    have hzI : z ∈ I := I.add_mem hxI ((Ideal.span_le.mpr hxs) hy)
    let hQ : Nontrivial Q := nontrivial_quotSMulTop_of_mem_maximalIdeal M (IsLocalRing.le_maximalIdeal hI hzI)
    have hDepthQ : (xs.length : ℕ∞) ≤ I.depth (ModuleCat.of R Q) :=
      le_idealDepth_quotSMulTop hzreg (by simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hgrade)
    have hAnnLe : Module.annihilator R M ≤ Module.annihilator R Q :=
      LinearMap.annihilator_le_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    have hZAnn : z ∈ Module.annihilator R Q := by
      have hEq : (Ideal.span {z}) • (⊤ : Submodule R M) = z • ⊤ :=
        Submodule.ideal_span_singleton_smul z ⊤
      change z ∈ Module.annihilator R (M ⧸ (z • (⊤ : Submodule R M)))
      rw [← hEq]
      exact ideal_le_annihilator_quot_smul_top (M := M) (Ideal.span {z}) (Ideal.subset_span (by simp))
    have hx' : x ∈ ofList xs ⊔ Module.annihilator R Q := by
      have hzy : z - y = x := add_sub_cancel_right x y
      rw [← hzy]
      exact Ideal.sub_mem _ (Ideal.mem_sup_right hZAnn) (Ideal.mem_sup_left hy)
    have hGenQ : I ≤ ofList xs ⊔ Module.annihilator R Q :=
      hgen.trans (sup_le
        (by rw [ofList_cons]; exact sup_le (span_singleton_le_iff_mem _ |>.mpr hx') le_sup_left)
        (hAnnLe.trans le_sup_right))
    have hTail : IsRegular Q xs := ih hxs hGenQ hDepthQ
    exact isRegular_cons_of_add_mem_ofList (IsLocalRing.le_maximalIdeal hI hxI)
      (fun a ha ↦ IsLocalRing.le_maximalIdeal hI (hxs a ha)) hy
      ((isRegular_cons_iff M z xs).mpr ⟨hzreg, hTail⟩)

/-- At the grade bound every generating list of a proper ideal is regular. -/
theorem isRegular_of_length_le_idealDepth_ofList
    (K : Type u) [Field K] [Infinite K] [Algebra K R] [Nontrivial M] (xs : List R)
    (hI : (ofList xs : Ideal R) ≠ ⊤)
    (hg : (xs.length : ℕ∞) ≤ (ofList xs).depth (ModuleCat.of R M)) : IsRegular M xs :=
  isRegular_of_length_le_idealDepth_of_le_sup_annihilator K (ofList xs) hI xs
    (fun _ hr ↦ Ideal.subset_span hr) le_sup_left hg

end QtSelection.Algebra
