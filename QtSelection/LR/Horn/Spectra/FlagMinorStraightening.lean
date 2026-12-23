import QtSelection.LR.Horn.Spectra.FlagMinorExchange
import QtSelection.LR.Horn.Spectra.FlagMinorExchangeOrder
import QtSelection.LR.Horn.Spectra.FlagMinorLeadingTerm

/-!
# Straightening a pair of flag minors

The exchange relation expresses a product at a row violation as a
linear combination of products with lower sum of the first column's
entries and the same combined sum of the two columns' entries.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {R : Type*} [CommRing R] {n a b c d : ℕ}

private abbrev FlagRing (R : Type*) [CommRing R] (n : ℕ) := MvPolynomial (Fin n × Fin n) R

private def flagRows (h : a + b ≤ n) (i : Fin n) (j : Fin (a + b)) : FlagRing R n :=
  MvPolynomial.X (i, Fin.castLE h j)

private theorem sum_val_append {m k : ℕ} (u : Fin m → Fin n) (v : Fin k → Fin n) :
    (∑ i, (Fin.append u v i).val) = (∑ i, (u i).val) + ∑ j, (v j).val := by
  simp [Fin.sum_univ_add]

private theorem flagPrefixMinor_left_eq_det (h : a + b ≤ n) (u : Fin a → Fin n) (v : Fin b → Fin n) :
    flagPrefixMinor R h (Fin.append u v) =
      (Matrix.of (Fin.append (flagRows h ∘ u) (flagRows h ∘ v))).det := by
  apply congrArg Matrix.det
  ext i j
  cases i using Fin.addCases <;> simp [flagPrefixFrame, flagRows]

private theorem flagPrefixMinor_right_eq_det (h : a + b ≤ n) (hl : c + d ≤ a + b)
    (u : Fin c → Fin n) (v : Fin d → Fin n) :
    flagPrefixMinor R (hl.trans h) (Fin.append u v) =
      (Matrix.of fun i j ↦ Fin.append (flagRows h ∘ u) (flagRows h ∘ v) i (Fin.castLE hl j)).det := by
  apply congrArg Matrix.det
  ext i j
  cases i using Fin.addCases <;> simp [flagPrefixFrame, flagRows]

/-- A separated tail and head can be exchanged to lower the first
column's sum. The combined sum of both columns stays fixed. -/
theorem flagPrefixMinor_mul_mem_span_of_separated (h : a + b ≤ n) (hl : c + d ≤ a + b) (hcard : a < c)
    (leftTop : Fin a → Fin n) (leftTail : Fin b → Fin n)
    (rightHead : Fin c → Fin n) (rightBottom : Fin d → Fin n)
    (hsep : ∀ i j, rightHead j < leftTail i) :
    flagPrefixMinor R h (Fin.append leftTop leftTail) *
      flagPrefixMinor R (hl.trans h) (Fin.append rightHead rightBottom) ∈
      Submodule.span R {P | ∃ u : Fin (a + b) → Fin n, ∃ v : Fin (c + d) → Fin n,
        (∑ i, (u i).val) < ∑ i, (Fin.append leftTop leftTail i).val ∧
        (∑ i, (u i).val) + (∑ j, (v j).val) = (∑ i, (Fin.append leftTop leftTail i).val) +
          (∑ j, (Fin.append rightHead rightBottom j).val) ∧
        P = flagPrefixMinor R h u * flagPrefixMinor R (hl.trans h) v} := by
  classical
  let w : Fin b ⊕ Fin c → Fin n := Sum.elim leftTail rightHead
  let T : Equiv.Perm.ModSumCongr (Fin b) (Fin c) → FlagRing R n :=
    flagMinorExchangeTerm hl (flagRows h ∘ leftTop) (flagRows h ∘ rightBottom) (flagRows h ∘ w)
  let q₀ : Equiv.Perm.ModSumCongr (Fin b) (Fin c) := Quotient.mk'' 1
  let A := flagPrefixMinor R h (Fin.append leftTop leftTail) *
    flagPrefixMinor R (hl.trans h) (Fin.append rightHead rightBottom)
  let S : Submodule R (FlagRing R n) := Submodule.span R {P | ∃ u : Fin (a + b) → Fin n, ∃ v : Fin (c + d) → Fin n,
    (∑ i, (u i).val) < ∑ i, (Fin.append leftTop leftTail i).val ∧
    (∑ i, (u i).val) + (∑ j, (v j).val) = (∑ i, (Fin.append leftTop leftTail i).val) +
      (∑ j, (Fin.append rightHead rightBottom j).val) ∧
      P = flagPrefixMinor R h u * flagPrefixMinor R (hl.trans h) v}
  change A ∈ S
  have hT (σ : Equiv.Perm (Fin b ⊕ Fin c)) : T (Quotient.mk'' σ) = Equiv.Perm.sign σ •
      (flagPrefixMinor R h (Fin.append leftTop (fun i ↦ w (σ (.inl i)))) *
       flagPrefixMinor R (hl.trans h) (Fin.append (fun i ↦ w (σ (.inr i))) rightBottom)) := by
    dsimp only [T]
    rw [flagMinorExchangeTerm_mk, flagPrefixMinor_left_eq_det, flagPrefixMinor_right_eq_det]
    rfl
  have hidentity : T q₀ = A := by
    simpa [q₀, A, w] using hT 1
  have hsum : (∑ q, T q) = 0 := sum_flagMinorExchangeTerm_eq_zero (R := FlagRing R n) hl (by omega)
    (flagRows h ∘ leftTop) (flagRows h ∘ rightBottom) (flagRows h ∘ w)
  rw [← Finset.add_sum_erase _ T (Finset.mem_univ q₀), hidentity] at hsum
  rw [eq_neg_iff_add_eq_zero.mpr hsum]
  apply S.neg_mem
  apply S.sum_mem
  intro q hq
  have hqne := (Finset.mem_erase.mp hq).1
  obtain ⟨σ, rfl⟩ := Quotient.exists_rep q
  rw [hT, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
  apply S.smul_mem
  apply Submodule.subset_span
  refine ⟨_, _, ?_, ?_, rfl⟩
  · simp only [sum_val_append]
    have hlt := sum_left_lt_of_nonidentity_shuffle (fun j ↦ (w j).val) hsep σ hqne
    exact Nat.add_lt_add_left hlt _
  · simp only [sum_val_append]
    have heq := sum_shuffle_left_add_sum_right (fun j ↦ (w j).val) σ
    change (∑ i : Fin b, (w (σ (.inl i))).val) + (∑ j : Fin c, (w (σ (.inr j))).val) =
      (∑ i : Fin b, (leftTail i).val) + ∑ j : Fin c, (rightHead j).val at heq
    omega

end QtSelection.LR.Horn
