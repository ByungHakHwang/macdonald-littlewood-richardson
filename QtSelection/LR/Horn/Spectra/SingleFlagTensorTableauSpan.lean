import QtSelection.LR.Horn.Spectra.FlagTableauCharacter
import QtSelection.LR.Horn.Spectra.FlagColumnHeightEnumeration
import QtSelection.LR.Horn.Spectra.SingleFlagTensorPolynomial

/-!
# The single-flag tensor coordinate span

A length-preserving enumeration of the repeated prefixes by the
columns of a diagram identifies their polynomial coordinate span with
that diagram's flag minor span.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] {r N : ι → ℕ} {n : ℕ} {μ : YoungDiagram}

private abbrev RepeatedPrefix (ι : Type*) (N : ι → ℕ) := Σ s, Fin (N s)
private abbrev Columns (μ : YoungDiagram) := Fin (μ.rowLen 0)
private abbrev ColumnOrder (n k : ℕ) := Fin k ↪o Fin n

private theorem compare_flagPrefixMinor {a b : ℕ} (e : a = b) (ha : a ≤ n) (hb : b ≤ n)
    (u : Fin a → Fin n) (v : Fin b → Fin n) (he : u = v ∘ Fin.cast e) :
    flagPrefixMinor ℂ ha u = flagPrefixMinor ℂ hb v := by
  subst b
  rw [he]
  rfl

private theorem singleFlagTensorPolynomial_eq_columnFillingFlagProduct
    (h : ∀ s, r s ≤ n) (hμ : μ.colLen 0 ≤ n)
    (e : RepeatedPrefix ι N ≃ Columns μ) (he : ∀ p, r p.1 = μ.colLen (e p))
    (x : PluckerTensorIndex (Fin n) r N) (C : FlagColumnFilling n μ)
    (hC : ∀ p, (Set.powersetCard.ofFinEmbEquiv.symm (x p) : Fin (r p.1) → Fin n) = C (e p) ∘ Fin.cast (he p)) :
    singleFlagTensorPolynomial h N x = columnFillingFlagProduct ℂ hμ C := by
  classical
  change (∏ p : RepeatedPrefix ι N, flagPrefixMinor ℂ (h p.1) (Set.powersetCard.ofFinEmbEquiv.symm (x p))) = _
  let minor (j : Columns μ) := flagPrefixMinor ℂ ((μ.colLen_anti _ _ j.val.zero_le).trans hμ) (C j)
  change _ = ∏ j, minor j
  rw [← Equiv.prod_comp e minor]
  apply Finset.prod_congr rfl
  intro p _
  exact compare_flagPrefixMinor (he p) _ _ _ _ (hC p)

/-- The tensor coordinate polynomials and all flag minor products
generate the same submodule, when the prefix lengths are the diagram's
column lengths with their multiplicities. -/
theorem span_singleFlagTensorPolynomial_eq_flagMinorSpan
    (h : ∀ s, r s ≤ n) (hμ : μ.colLen 0 ≤ n)
    (e : RepeatedPrefix ι N ≃ Columns μ) (he : ∀ p, r p.1 = μ.colLen (e p)) :
    Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h N)) = flagMinorSpan ℂ hμ := by
  classical
  let S := Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h N))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro P ⟨x,rfl⟩
    have he' (j : Columns μ) : r (e.symm j).1 = μ.colLen j := by simpa using he (e.symm j)
    let C (j : Columns μ) (i : Fin (μ.colLen j)) : Fin n :=
      Set.powersetCard.ofFinEmbEquiv.symm (x (e.symm j)) (Fin.cast (he' j).symm i)
    have hC (p : RepeatedPrefix ι N) : (Set.powersetCard.ofFinEmbEquiv.symm (x p) : Fin (r p.1) → Fin n) =
        C (e p) ∘ Fin.cast (he p) := by
      funext i
      have hreindex (q : RepeatedPrefix ι N) (hq : q = p) (j : Fin (r q.1)) (hj : j.val = i.val) :
          Set.powersetCard.ofFinEmbEquiv.symm (x p) i = Set.powersetCard.ofFinEmbEquiv.symm (x q) j := by
        subst q
        rw [Fin.ext hj]
      exact hreindex (e.symm (e p)) (e.symm_apply_apply p) _ rfl
    rw [singleFlagTensorPolynomial_eq_columnFillingFlagProduct h hμ e he x C hC]
    exact Submodule.subset_span (Set.mem_range_self C)
  · apply Submodule.span_le.mpr
    rintro P ⟨C,rfl⟩
    change columnFillingFlagProduct ℂ hμ C ∈ S
    by_cases hinj : ∀ j, Function.Injective (C j)
    · obtain ⟨D, hD, _, q, hq⟩ := exists_sorted_columnFilling (R := ℂ) hμ C hinj
      let rowChoice (p : RepeatedPrefix ι N) : ColumnOrder n (r p.1) :=
        OrderEmbedding.ofStrictMono (D (e p) ∘ Fin.cast (he p)) (fun i j hij ↦ hD (e p) hij)
      let x : PluckerTensorIndex (Fin n) r N := fun p ↦ Set.powersetCard.ofFinEmbEquiv (rowChoice p)
      have hx (p : RepeatedPrefix ι N) : (Set.powersetCard.ofFinEmbEquiv.symm (x p) : Fin (r p.1) → Fin n) =
          D (e p) ∘ Fin.cast (he p) := by
        simp only [x, Equiv.symm_apply_apply]
        rfl
      rw [hq, ← singleFlagTensorPolynomial_eq_columnFillingFlagProduct h hμ e he x D hx]
      exact S.smul_mem q (Submodule.subset_span (Set.mem_range_self x))
    · push Not at hinj
      obtain ⟨j,hj⟩ := hinj
      rw [columnFillingFlagProduct_eq_zero_of_repeat hμ C j hj]
      exact S.zero_mem

/-- In each height, use the difference of the two corresponding row
lengths as its multiplicity among the repeated prefixes. -/
theorem span_singleFlagTensorPolynomial_rowGaps_eq_flagMinorSpan {p : ℕ}
    (hμ : μ.colLen 0 ≤ p) (hp : p ≤ n) :
    Submodule.span ℂ (Set.range (singleFlagTensorPolynomial (r := fun i : Fin p ↦ i.val+1)
      (fun i ↦ (Nat.succ_le_of_lt i.isLt).trans hp) (fun i ↦ μ.rowLen i - μ.rowLen (i.val+1)))) =
      flagMinorSpan ℂ (hμ.trans hp) :=
  span_singleFlagTensorPolynomial_eq_flagMinorSpan _ _ (rowGapPrefixSlotsEquiv hμ)
    (fun s ↦ (colLen_rowGapPrefixSlotsEquiv hμ s).symm)

end QtSelection.LR.Horn
