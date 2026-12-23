import QtSelection.LR.Horn.Spectra.FlagColumnFilling
import QtSelection.LR.Horn.Spectra.FlagMinorRowInversion

/-!
# Straightening flag minor products into tableau products

Give column `j` weight `width - j`. The weighted sum of the selected
row indices is unchanged by sorting inside a column, and strictly
decreases in every term of a straightening at an adjacent row inversion.
-/

noncomputable section

open TauCeti

namespace QtSelection.LR.Horn

variable {n : ℕ} {μ : YoungDiagram}

private abbrev Columns (μ : YoungDiagram) := Fin (μ.rowLen 0)

private def fillingPotential (C : FlagColumnFilling n μ) : ℕ :=
  ∑ j : Columns μ, (μ.rowLen 0 - j.val) * columnFillingSum C j

private def otherColumns (j k : Columns μ) : Finset (Columns μ) := (Finset.univ.erase j).erase k

private theorem prod_split_two_columns {M : Type*} [CommMonoid M] (f : Columns μ → M)
    {j k : Columns μ} (hjk : j ≠ k) :
    ∏ i, f i = (∏ i ∈ otherColumns j k, f i) * (f j * f k) := by
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  unfold otherColumns
  ac_rfl

private theorem sum_split_two_columns {M : Type*} [AddCommMonoid M] (f : Columns μ → M)
    {j k : Columns μ} (hjk : j ≠ k) :
    ∑ i, f i = (∑ i ∈ otherColumns j k, f i) + (f j + f k) := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ j),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  unfold otherColumns
  ac_rfl

private theorem weightedPair_lt {w a b c d : ℕ} (hlt : a < c) (heq : a + b = c + d) :
    (w + 1) * a + w * b < (w + 1) * c + w * d := by
  have hfactor (x y : ℕ) : (w + 1) * x + w * y = w * (x + y) + x := by
    rw [Nat.add_mul, Nat.mul_add, one_mul]
    ac_rfl
  rw [hfactor, hfactor, heq]
  exact Nat.add_lt_add_left hlt _

/-- Every product of flag minors of the prescribed column lengths is
a linear combination of the products indexed by bounded tableaux. -/
theorem columnFillingFlagProduct_mem_span_tableau {R : Type*} [CommRing R] (h : μ.colLen 0 ≤ n)
    (C : FlagColumnFilling n μ) :
    columnFillingFlagProduct R h C ∈ Submodule.span R (Set.range (tableauFlagProduct R h)) := by
  classical
  let P := columnFillingFlagProduct R h
  let S := Submodule.span R (Set.range (tableauFlagProduct R h))
  have hgeneral (m : ℕ) : ∀ D : FlagColumnFilling n μ, fillingPotential D = m → P D ∈ S := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro D hm
      by_cases hinj : ∀ j, Function.Injective (D j)
      · obtain ⟨E, hE, hsums, t, ht⟩ := exists_sorted_columnFilling (R := R) h D hinj
        have hmE : fillingPotential E = m := by
          rw [← hm]
          simp only [fillingPotential, hsums]
        change columnFillingFlagProduct R h D ∈ S
        rw [ht]
        apply S.smul_mem
        by_cases hrow : ∀ i j, (i,j+1) ∈ μ → columnFillingEntry E i j ≤ columnFillingEntry E i (j+1)
        · obtain ⟨T, hT⟩ := exists_tableau_of_columnFilling E hE hrow
          rw [show E = (fun j : Columns μ ↦ tableauColumnIndex T j) from (funext hT).symm]
          exact Submodule.subset_span (Set.mem_range_self T)
        · push Not at hrow
          obtain ⟨i, j, hcell, hlt⟩ := hrow
          have hjr : j+1 < μ.rowLen 0 := (YoungDiagram.mem_iff_lt_rowLen.mp hcell).trans_le
            (μ.rowLen_anti _ _ (Nat.zero_le i))
          let l : Columns μ := ⟨j, (Nat.lt_succ_self _).trans hjr⟩
          let r : Columns μ := ⟨j+1,hjr⟩
          have hne : l ≠ r := by
            intro he
            have hz := congrArg Fin.val he
            change j = j+1 at hz
            omega
          have hlen : μ.colLen r ≤ μ.colLen l := μ.colLen_anti _ _ (Nat.le_succ j)
          let k : Fin (μ.colLen r) := ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hcell⟩
          have hinv : E r k < E l (Fin.castLE hlen k) := by
            change (E r k).val < (E l (Fin.castLE hlen k)).val
            rw [← columnFillingEntry_apply E r k, ← columnFillingEntry_apply E l (Fin.castLE hlen k)]
            exact hlt
          let H (j : Columns μ) : μ.colLen j ≤ n := (μ.colLen_anti _ _ j.val.zero_le).trans h
          let minor (F : FlagColumnFilling n μ) (j : Columns μ) := flagPrefixMinor R (H j) (F j)
          let B := ∏ j ∈ otherColumns l r, minor E j
          let mulB := LinearMap.mul R (MvPolynomial (Fin n × Fin n) R) B
          have hsplit (F : FlagColumnFilling n μ) : P F =
              (∏ j ∈ otherColumns l r, minor F j) * (minor F l * minor F r) :=
            prod_split_two_columns (minor F) hne
          have hpair := flagPrefixMinor_mul_mem_span_of_row_inversion (R := R) (H l) hlen (E l) (E r)
            (hE l).monotone (hE r).monotone k hinv
          change P E ∈ S
          rw [hsplit E]
          change minor E l * minor E r ∈ S.comap mulB
          refine (Submodule.span_le.mpr ?_) hpair
          rintro X ⟨u, v, hleft, htotal, rfl⟩
          let F := Function.update (Function.update E l u) r v
          have hFl : F l = u := by simp [F, hne]
          have hFr : F r = v := by simp [F]
          have hsame (j : Columns μ) (hj : j ∈ otherColumns l r) : F j = E j := by
            have hr := (Finset.mem_erase.mp hj).1
            have hl := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [F, hr, hl]
          have hpot : fillingPotential F < fillingPotential E := by
            unfold fillingPotential
            rw [sum_split_two_columns _ hne, sum_split_two_columns _ hne]
            have hrest : (∑ j ∈ otherColumns l r, (μ.rowLen 0 - j.val) * columnFillingSum F j) =
                ∑ j ∈ otherColumns l r, (μ.rowLen 0 - j.val) * columnFillingSum E j := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [columnFillingSum, hsame j hj]
            have hweight : μ.rowLen 0 - l.val = (μ.rowLen 0 - r.val) + 1 := by
              change μ.rowLen 0 - j = μ.rowLen 0 - (j + 1) + 1
              omega
            rw [hrest, hweight]
            apply Nat.add_lt_add_left
            apply weightedPair_lt
            · simpa [columnFillingSum, hFl] using hleft
            · simpa [columnFillingSum, hFl, hFr] using htotal
          have hF := ih (fillingPotential F) (hmE ▸ hpot) F rfl
          rw [hsplit F] at hF
          have hrest : (∏ j ∈ otherColumns l r, minor F j) = B :=
            Finset.prod_congr rfl fun j hj ↦ by simp [minor, hsame j hj]
          rw [hrest] at hF
          simpa [minor, hFl, hFr, mulB, LinearMap.mul_apply'] using hF
      · push Not at hinj
        obtain ⟨j, hj⟩ := hinj
        change columnFillingFlagProduct R h D ∈ S
        rw [columnFillingFlagProduct_eq_zero_of_repeat h D j hj]
        exact S.zero_mem
  exact hgeneral (fillingPotential C) C rfl

/-- Tableau products span the submodule generated by all products of
the same column lengths. -/
theorem span_columnFillingFlagProduct_eq_span_tableauFlagProduct (R : Type*) [CommRing R]
    (h : μ.colLen 0 ≤ n) : Submodule.span R (Set.range (columnFillingFlagProduct R h)) =
      Submodule.span R (Set.range (tableauFlagProduct R h)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨C,rfl⟩
    exact columnFillingFlagProduct_mem_span_tableau h C
  · apply Submodule.span_mono
    rintro _ ⟨T,rfl⟩
    exact ⟨fun j ↦ tableauColumnIndex T j, rfl⟩

end QtSelection.LR.Horn
