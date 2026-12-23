import QtSelection.LR.Horn.Spectra.FlagMinorStraightening

/-!
# Straightening at a row inversion

A row inversion separates a suffix of the left column from a prefix
of the right column. The exchange relation straightens the pair at that
cut and lowers the sum of the left column's entries.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {R : Type*} [CommRing R] {n p q : ℕ}

private theorem flagPrefixMinor_comp_cast {r s : ℕ} (he : r = s) (hr : r ≤ n) (hs : s ≤ n)
    (u : Fin s → Fin n) : flagPrefixMinor R hr (u ∘ Fin.cast he) = flagPrefixMinor R hs u := by
  subst s
  rfl

private theorem sum_val_comp_cast {r s : ℕ} (he : r = s) (u : Fin s → Fin n) :
    (∑ i : Fin r, (u (Fin.cast he i)).val) = ∑ j : Fin s, (u j).val :=
  Equiv.sum_comp (finCongr he) (fun j ↦ (u j).val)

/-- At an inverted row, the product of the two column minors belongs to
the span of products with strictly smaller left sum and the same total. -/
theorem flagPrefixMinor_mul_mem_span_of_row_inversion (hp : p ≤ n) (hq : q ≤ p)
    (u : Fin p → Fin n) (v : Fin q → Fin n) (hu : Monotone u) (hv : Monotone v)
    (k : Fin q) (hk : v k < u (Fin.castLE hq k)) :
    flagPrefixMinor R hp u * flagPrefixMinor R (hq.trans hp) v ∈
      Submodule.span R {P | ∃ u' : Fin p → Fin n, ∃ v' : Fin q → Fin n,
        (∑ i, (u' i).val) < ∑ i, (u i).val ∧
        (∑ i, (u' i).val) + (∑ j, (v' j).val) = (∑ i, (u i).val) + (∑ j, (v j).val) ∧
        P = flagPrefixMinor R hp u' * flagPrefixMinor R (hq.trans hp) v'} := by
  let a := k.val
  let b := p - a
  let c := a + 1
  let d := q - c
  have hkp := k.isLt.trans_le hq
  have eP : a + b = p := Nat.add_sub_of_le hkp.le
  have eQ : c + d = q := Nat.add_sub_of_le k.isLt
  have hp' : a + b ≤ n := eP ▸ hp
  have hq' : c + d ≤ a + b := eP ▸ eQ ▸ hq
  let leftTop (i : Fin a) := u (Fin.cast eP (Fin.castAdd b i))
  let leftTail (i : Fin b) := u (Fin.cast eP (Fin.natAdd a i))
  let rightHead (i : Fin c) := v (Fin.cast eQ (Fin.castAdd d i))
  let rightBottom (i : Fin d) := v (Fin.cast eQ (Fin.natAdd c i))
  have hsep (i : Fin b) (j : Fin c) : rightHead j < leftTail i := by
    have hj : Fin.cast eQ (Fin.castAdd d j) ≤ k := Nat.le_of_lt_succ j.isLt
    have hi : Fin.castLE hq k ≤ Fin.cast eP (Fin.natAdd a i) := Nat.le_add_right _ _
    exact (hv hj).trans_lt (hk.trans_le (hu hi))
  have hU : Fin.append leftTop leftTail = u ∘ Fin.cast eP := by
    rw [← Fin.append_castAdd_natAdd (f := u ∘ Fin.cast eP)]
    rfl
  have hV : Fin.append rightHead rightBottom = v ∘ Fin.cast eQ := by
    rw [← Fin.append_castAdd_natAdd (f := v ∘ Fin.cast eQ)]
    rfl
  have hstraight := flagPrefixMinor_mul_mem_span_of_separated (R := R) hp' hq' (Nat.lt_succ_self a)
    leftTop leftTail rightHead rightBottom hsep
  rw [hU, hV, flagPrefixMinor_comp_cast eP hp' hp, flagPrefixMinor_comp_cast eQ (hq'.trans hp') (hq.trans hp)]
    at hstraight
  simp_rw [Function.comp_apply, sum_val_comp_cast] at hstraight
  refine (Submodule.span_le.mpr ?_) hstraight
  rintro P ⟨u', v', hleft, htotal, rfl⟩
  apply Submodule.subset_span
  refine ⟨u' ∘ Fin.cast eP.symm, v' ∘ Fin.cast eQ.symm, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, sum_val_comp_cast] using hleft
  · simpa only [Function.comp_apply, sum_val_comp_cast] using htotal
  · rw [flagPrefixMinor_comp_cast eP.symm hp hp', flagPrefixMinor_comp_cast eQ.symm (hq.trans hp) (hq'.trans hp')]

end QtSelection.LR.Horn
