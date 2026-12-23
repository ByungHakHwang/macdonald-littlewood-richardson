module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Generators of a regular local ring's maximal ideal
-/

@[expose] public section

open IsLocalRing RingTheory.Sequence
open scoped Pointwise

namespace QtSelection.Algebra

universe u

variable {R : Type u} [CommRing R]

/-- A regular local ring has a generating list for its maximal ideal whose
length is the Krull dimension. -/
theorem exists_maximalIdeal_generating_list_of_isRegularLocalRing [IsRegularLocalRing R] :
    ∃ xs : List R, Ideal.ofList xs = maximalIdeal R ∧ (xs.length : WithBot ℕ∞) = ringKrullDim R := by
  classical
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R : Submodule R R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨s.toList, ?_, ?_⟩
  · change Ideal.span {r | r ∈ s.toList} = _
    rw [show {r | r ∈ s.toList} = (s : Set R) by ext; simp]
    exact hspan
  · rw [Finset.length_toList, hs]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal

private theorem spanFinrank_ofList_le_length (xs : List R) :
    (Ideal.ofList xs : Ideal R).spanFinrank ≤ xs.length := by
  classical
  change (Ideal.span {r | r ∈ xs}).spanFinrank ≤ xs.length
  rw [show {r | r ∈ xs} = (xs.toFinset : Set R) by ext; simp]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite xs.toFinset.finite_toSet).trans
    (Set.ncard_coe_finset xs.toFinset ▸ List.toFinset_card_le xs)

private theorem headQuotientRegular [IsLocalRing R] [IsNoetherianRing R] (x : R) (xs : List R)
    [IsLocalRing (R ⧸ Ideal.span {x})] [IsNoetherianRing (R ⧸ Ideal.span {x})]
    (hMax : Ideal.ofList (x :: xs) = maximalIdeal R)
    (hLen : ((x :: xs).length : WithBot ℕ∞) = ringKrullDim R) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      Ideal.ofList (xs.map (Ideal.Quotient.mk (Ideal.span {x}))) = maximalIdeal (R ⧸ Ideal.span {x}) ∧
      (xs.length : WithBot ℕ∞) = ringKrullDim (R ⧸ Ideal.span {x}) := by
  let J : Ideal R := Ideal.span {x}
  let Q := R ⧸ J
  let π := Ideal.Quotient.mk J
  have hx : x ∈ maximalIdeal R := hMax ▸ Ideal.subset_span List.mem_cons_self
  have hMap : Ideal.map π (maximalIdeal R) = maximalIdeal Q :=
    IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have hTail : Ideal.ofList (xs.map π) = maximalIdeal Q := by
    rw [← Ideal.map_ofList, ← hMap, ← hMax, Ideal.ofList_cons, Ideal.map_sup,
      show Ideal.map π J = ⊥ from Ideal.map_quotient_self J, bot_sup_eq]
  have hGen : (maximalIdeal Q).spanFinrank ≤ xs.length := by
    rw [← hTail, ← List.length_map π]
    exact spanFinrank_ofList_le_length (xs.map π)
  have hLower : (xs.length : WithBot ℕ∞) ≤ ringKrullDim Q := by
    apply (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp
    rw [← Nat.cast_add, ← List.length_cons, hLen]
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact Ideal.height_le_ringKrullDim_quotient_add_one hx
  have hGen' : ((maximalIdeal Q).spanFinrank : WithBot ℕ∞) ≤ xs.length := by exact_mod_cast hGen
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le Q (hGen'.trans hLower),
    hTail, le_antisymm hLower ((ringKrullDim_le_spanFinrank_maximalIdeal Q).trans hGen')⟩

private theorem mem_maximalIdeal_of_mem_generating_list [IsLocalRing R] {xs : List R}
    (hMax : Ideal.ofList xs = maximalIdeal R) {x : R} (hx : x ∈ xs) :
    x ∈ maximalIdeal R :=
  hMax ▸ Ideal.subset_span hx

private theorem head_notMem_tail [IsLocalRing R] [IsNoetherianRing R] {x : R}
    {xs : List R} (hMax : Ideal.ofList (x :: xs) = maximalIdeal R)
    (hLen : ((x :: xs).length : WithBot ℕ∞) = ringKrullDim R) : x ∉ Ideal.ofList xs := by
  intro hx
  have hSpan : Ideal.span {x} ≤ Ideal.ofList xs :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hEliminate : Ideal.ofList xs = maximalIdeal R := by
    simpa only [Ideal.ofList_cons, sup_eq_right.mpr hSpan] using hMax
  have hBound : ringKrullDim R ≤ (xs.length : WithBot ℕ∞) := by
    apply (ringKrullDim_le_spanFinrank_maximalIdeal R).trans
    rw [← hEliminate]
    exact_mod_cast spanFinrank_ofList_le_length xs
  rw [← hLen] at hBound
  have : (x :: xs).length ≤ xs.length := by exact_mod_cast hBound
  simp at this

private theorem exists_principal_power_factor [IsLocalRing R] [IsNoetherianRing R]
    {x a : R} (hx : x ∈ maximalIdeal R) (ha : a ≠ 0) :
    ∃ (k : ℕ) (b : R), b ∉ Ideal.span {x} ∧ a = x ^ k * b := by
  let J : Ideal R := Ideal.span {x}
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top (inferInstance : (maximalIdeal R).IsMaximal).ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have hNot : ∃ n : ℕ, a ∉ J ^ n := by
    by_contra! hAll
    have hMem : a ∈ ⨅ n : ℕ, J ^ n := (Submodule.mem_iInf _).mpr hAll
    rw [J.iInf_pow_eq_bot_of_isLocalRing hJ] at hMem
    exact ha (Ideal.mem_bot.mp hMem)
  obtain ⟨n, hn⟩ := hNot
  induction n generalizing a with
  | zero => simp at hn
  | succ n ih =>
    by_cases haJ : a ∈ J
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp haJ
      have hEq : a = x * c := hc
      have hc0 : c ≠ 0 := by
        intro hc0
        exact ha (by simp [hEq, hc0])
      have hcN : c ∉ J ^ n := by
        intro hcN
        apply hn
        rw [pow_succ']
        exact Ideal.mem_span_singleton_mul.mpr ⟨c, hcN, hEq.symm⟩
      obtain ⟨k, b, hb, hcb⟩ := ih hc0 hcN
      exact ⟨k+1, b, hb, by rw [hEq, hcb, pow_succ', mul_assoc]⟩
    · exact ⟨0, a, haJ, by simp⟩

private theorem principal_maximalIdeal_isSMulRegular [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hMax : Ideal.span {x} = maximalIdeal R) (hDim : ringKrullDim R = 1) :
    IsSMulRegular R x := by
  have hx : x ∈ maximalIdeal R := hMax ▸ Ideal.subset_span (Set.mem_singleton x)
  have hNotNilpotent : ¬ IsNilpotent x := by
    rintro ⟨n, hn⟩
    have hNilpotent : IsNilpotent (maximalIdeal R) := by
      refine ⟨n, ?_⟩
      rw [← hMax, Ideal.span_singleton_pow, hn, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    have hArt := (isArtinianRing_iff_isNilpotent_maximalIdeal R).mpr hNilpotent
    have hZero := Ring.krullDimLE_iff.mp (isArtinianRing_iff_krullDimLE_zero.mp hArt)
    rw [hDim] at hZero
    exact (not_le_of_gt (by exact_mod_cast Nat.zero_lt_one : (0 : WithBot ℕ∞) < 1))
      (by simpa only [Nat.cast_zero] using hZero)
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro a ha
  change x * a = 0 at ha
  by_contra ha0
  obtain ⟨k, b, hb, rfl⟩ := exists_principal_power_factor hx ha0
  have hbUnit : IsUnit b := notMem_maximalIdeal.mp (hMax ▸ hb)
  rw [← mul_assoc, ← pow_succ'] at ha
  exact hNotNilpotent ⟨k+1, hbUnit.mul_left_eq_zero.mp ha⟩

private theorem isDomain_of_principal_prime_and_regular [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hPrime : (Ideal.span {x}).IsPrime)
    (hReg : IsSMulRegular R x) : IsDomain R := by
  let : NoZeroDivisors R := ⟨by
    intro a b hab
    by_contra! h
    obtain ⟨k, u, hu, rfl⟩ := exists_principal_power_factor hx h.1
    obtain ⟨l, v, hv, rfl⟩ := exists_principal_power_factor hx h.2
    have hxNZ : x ∈ nonZeroDivisors R :=
      mem_nonZeroDivisors_iff_left.mpr (isSMulRegular_iff_right_eq_zero_of_smul.mp hReg)
    have hProd : x ^ (k+l) * (u*v) = 0 := by
      rw [pow_add, mul_mul_mul_comm, hab]
    have huv := (mem_nonZeroDivisors_iff_left.mp (pow_mem hxNZ (k+l))) (u*v) hProd
    exact (hPrime.mem_or_mem (huv ▸ (Ideal.span {x}).zero_mem : u*v ∈ Ideal.span {x})).elim hu hv⟩
  exact NoZeroDivisors.to_isDomain R

private theorem ofList_add_pow_swap (x y : R) (ys : List R) (n : ℕ) :
    Ideal.ofList ((y + x ^ (n+2)) :: x :: ys) = Ideal.ofList (x :: y :: ys) := by
  let I := Ideal.ofList (x :: y :: ys)
  let J := Ideal.ofList ((y + x ^ (n+2)) :: x :: ys)
  have hxI : x ∈ I := Ideal.subset_span List.mem_cons_self
  have hyI : y ∈ I := Ideal.subset_span (List.mem_cons_of_mem _ List.mem_cons_self)
  have hxJ : x ∈ J := Ideal.subset_span (List.mem_cons_of_mem _ List.mem_cons_self)
  have hzJ : y + x ^ (n+2) ∈ J := Ideal.subset_span List.mem_cons_self
  have hyJ : y ∈ J := by simpa using J.sub_mem hzJ (J.pow_mem_of_mem hxJ (n+2) (by omega))
  change J = I
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact I.add_mem hyI (I.pow_mem_of_mem hxI (n+2) (by omega))
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hxI
      · exact Ideal.subset_span (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
  · apply Ideal.span_le.mpr
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hxJ
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hyJ
      · exact Ideal.subset_span (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))

private theorem shifted_pow_notMem_span_shifted_pow [IsLocalRing R] {x y : R}
    (hx : x ∈ maximalIdeal R) {i j : ℕ} (hne : i ≠ j)
    (hPrime : (Ideal.span {y + x ^ (j+2)}).IsPrime) (hxAvoid : x ∉ Ideal.span {y + x ^ (j+2)}) :
    y + x ^ (i+2) ∉ Ideal.span {y + x ^ (j+2)} := by
  let J : Ideal R := Ideal.span {y + x ^ (j+2)}
  intro hi
  have hj : y + x ^ (j+2) ∈ J := Ideal.subset_span (Set.mem_singleton _)
  have hdiff : x ^ (i+2) - x ^ (j+2) ∈ J := by simpa using J.sub_mem hi hj
  have hsmall {a b : ℕ} (hab : a < b) (h : x ^ (a+2) - x ^ (b+2) ∈ J) : False := by
    have hPow : x ^ (b+2) = x ^ (a+2) * x ^ (b-a) := by
      rw [← pow_add, show (a+2) + (b-a) = b+2 by omega]
    rw [hPow, ← mul_one_sub] at h
    have hUnit : IsUnit (1 - x ^ (b-a)) :=
      isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal R).pow_mem_of_mem hx _ (by omega))
    refine hxAvoid (hPrime.mem_of_pow_mem (a+2) ?_)
    exact (hPrime.mem_or_mem h).resolve_right (fun hu ↦ hPrime.ne_top (J.eq_top_of_isUnit_mem hu hUnit))
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hsmall hij hdiff
  · exact hsmall hji (by simpa only [neg_sub] using J.neg_mem hdiff)

private theorem isSMulRegular_of_shifted_primes [IsLocalRing R] [IsNoetherianRing R]
    {x y : R} (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R)
    (hPrime : ∀ n : ℕ, (Ideal.span {y + x ^ (n+2)}).IsPrime)
    (hAvoid : ∀ n : ℕ, x ∉ Ideal.span {y + x ^ (n+2)}) : IsSMulRegular R x := by
  classical
  let z (n : ℕ) : R := y + x ^ (n+2)
  let J (n : ℕ) : Ideal R := Ideal.span {z n}
  have hz (n : ℕ) : z n ∈ maximalIdeal R :=
    (maximalIdeal R).add_mem hy ((maximalIdeal R).pow_mem_of_mem hx _ (by omega))
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro a ha
  change x * a = 0 at ha
  have haAll (n : ℕ) : a ∈ J n :=
    ((hPrime n).mem_or_mem (ha ▸ (J n).zero_mem : x*a ∈ J n)).resolve_left (hAvoid n)
  let F (n : ℕ) : R := ∏ i ∈ Finset.range n, z i
  have hFactor (n : ℕ) : F n ∣ a := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      have hFn : F n ∉ J n := by
        let : (J n).IsPrime := hPrime n
        apply Ideal.mem_primeCompl_iff.mp
        exact (J n).primeCompl.prod_mem fun i hi ↦ Ideal.mem_primeCompl_iff.mpr
          (shifted_pow_notMem_span_shifted_pow hx (Nat.ne_of_lt (Finset.mem_range.mp hi)) (hPrime n) (hAvoid n))
      have hbJ : b ∈ J n :=
        ((hPrime n).mem_or_mem (hb ▸ haAll n : F n * b ∈ J n)).resolve_left hFn
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hbJ
      refine ⟨c, ?_⟩
      rw [hb, hc, ← mul_assoc]
      simp only [F, Finset.prod_range_succ]
  have hPower (n : ℕ) : F n ∈ (maximalIdeal R) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      change (∏ i ∈ Finset.range (n+1), z i) ∈ _
      rw [Finset.prod_range_succ, pow_succ]
      exact Ideal.mul_mem_mul ih (hz n)
  have hMem : a ∈ ⨅ n : ℕ, (maximalIdeal R) ^ n :=
    (Submodule.mem_iInf _).mpr (fun n ↦ ((maximalIdeal R) ^ n).mem_of_dvd (hFactor n) (hPower n))
  rw [(maximalIdeal R).iInf_pow_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top'] at hMem
  exact Ideal.mem_bot.mp hMem

private theorem localDomain_and_regular_of_generators (d : ℕ) :
    ∀ (S : Type u) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (xs : List S),
      xs.length = d → Ideal.ofList xs = maximalIdeal S →
      (d : WithBot ℕ∞) = ringKrullDim S → IsDomain S ∧ IsRegular S xs := by
  induction d with
  | zero =>
    intro S _ _ _ xs hLen hMax _
    have hNil := List.length_eq_zero_iff.mp hLen
    subst xs
    let : Field S := (isField_iff_maximalIdeal_eq.mpr (by simpa using hMax.symm)).toField
    exact ⟨inferInstance, IsRegular.nil S S⟩
  | succ d ih =>
    intro S _ _ _ xs hLen hMax hDim
    cases xs with
    | nil => simp at hLen
    | cons x xs =>
      have hx : x ∈ maximalIdeal S := mem_maximalIdeal_of_mem_generating_list hMax List.mem_cons_self
      have hTailLen : xs.length = d := Nat.succ.inj hLen
      have hListDim : ((x :: xs).length : WithBot ℕ∞) = ringKrullDim S := by rwa [hLen]
      have quotientOfHead (z : S) (ys : List S) (hLen' : ys.length = d)
          (hMax' : Ideal.ofList (z :: ys) = maximalIdeal S) :
          (Ideal.span {z}).IsPrime ∧
            IsRegular (S ⧸ Ideal.span {z}) (ys.map (Ideal.Quotient.mk (Ideal.span {z}))) := by
        let J : Ideal S := Ideal.span {z}
        let Q := S ⧸ J
        let π := Ideal.Quotient.mk J
        have hz := mem_maximalIdeal_of_mem_generating_list hMax' List.mem_cons_self
        have hJ : J ≤ maximalIdeal S := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
        let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr
          (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hJ)
        let : IsLocalRing Q := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
        let : IsNoetherianRing Q := isNoetherianRing_of_surjective S Q π Ideal.Quotient.mk_surjective
        have hDim' : ((z :: ys).length : WithBot ℕ∞) = ringKrullDim S := by
          simpa only [List.length_cons, hLen'] using hDim
        obtain ⟨_, hQMax, hQDim⟩ := headQuotientRegular z ys hMax' hDim'
        rw [hLen'] at hQDim
        obtain ⟨hDom, hReg⟩ := ih Q (ys.map π) (by simp [hLen']) hQMax hQDim
        exact ⟨(Ideal.Quotient.isDomain_iff_prime J).mp hDom, hReg⟩
      obtain ⟨hPrime, hTailReg⟩ := quotientOfHead x xs hTailLen hMax
      have hReg : IsSMulRegular S x := by
        cases xs with
        | nil =>
          apply principal_maximalIdeal_isSMulRegular
          · simpa only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] using hMax
          · simpa using hListDim.symm
        | cons y ys =>
          apply isSMulRegular_of_shifted_primes hx
            (mem_maximalIdeal_of_mem_generating_list hMax (List.mem_cons_of_mem _ List.mem_cons_self))
          · intro n
            exact (quotientOfHead (y+x^(n+2)) (x :: ys) hTailLen
              ((ofList_add_pow_swap x y ys n).trans hMax)).1
          · intro n hn
            let z : S := y+x^(n+2)
            have hZMax : Ideal.ofList (x :: z :: ys) = maximalIdeal S := by
              calc
                Ideal.ofList (x :: z :: ys) = Ideal.ofList (z :: x :: ys) := by
                  simp only [Ideal.ofList_cons, sup_left_comm]
                _ = maximalIdeal S := (ofList_add_pow_swap x y ys n).trans hMax
            have hzTail : z ∈ Ideal.ofList (z :: ys) := Ideal.subset_span List.mem_cons_self
            have hSpan : Ideal.span {z} ≤ Ideal.ofList (z :: ys) :=
              Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzTail)
            exact head_notMem_tail hZMax hListDim (hSpan hn)
      refine ⟨isDomain_of_principal_prime_and_regular hx hPrime hReg,
        (isRegular_cons_iff S x xs).mpr ⟨hReg, ?_⟩⟩
      let J : Ideal S := Ideal.span {x}
      let Q := S ⧸ J
      have hJS : x • (⊤ : Submodule S S) = J := by
        rw [← Submodule.ideal_span_singleton_smul]
        change Ideal.span {x} • (⊤ : Ideal S) = J
        rw [Ideal.smul_eq_mul, Ideal.mul_top]
      let e : QuotSMulTop x S ≃ₗ[S] Q := Submodule.quotEquivOfEq _ _ hJS
      apply e.toAddEquiv.isRegular_congr (bs := xs.map (Ideal.Quotient.mk J)) ?_ |>.mpr hTailReg
      exact List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun r _ a ↦ by
          change e (r • a) = _
          rw [e.map_smul]
          rfl)

/-- Every minimal list of generators of the maximal ideal of a regular local
ring is a regular sequence. -/
theorem isRegular_of_maximalIdeal_of_length_eq_ringKrullDim [IsRegularLocalRing R]
    {xs : List R} (hMax : Ideal.ofList xs = maximalIdeal R)
    (hLen : (xs.length : WithBot ℕ∞) = ringKrullDim R) : IsRegular R xs :=
  (localDomain_and_regular_of_generators xs.length R xs rfl hMax hLen).2

/-- The maximal ideal of a regular local ring has a regular sequence of
generators with length equal to the Krull dimension. -/
theorem exists_regular_maximalIdeal_of_isRegularLocalRing [IsRegularLocalRing R] :
    ∃ xs : List R, Ideal.ofList xs = maximalIdeal R ∧ IsRegular R xs ∧
      (xs.length : WithBot ℕ∞) = ringKrullDim R := by
  obtain ⟨xs, hMax, hLen⟩ := exists_maximalIdeal_generating_list_of_isRegularLocalRing (R := R)
  exact ⟨xs, hMax, isRegular_of_maximalIdeal_of_length_eq_ringKrullDim hMax hLen, hLen⟩

end QtSelection.Algebra
