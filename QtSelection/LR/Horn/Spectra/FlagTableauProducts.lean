import QtSelection.LR.Horn.Spectra.FlagMinorLeadingTerm
import QtSelection.LR.Horn.Spectra.WeightedPolynomialLeadingTerm
import QtSelection.Upstream.TauCeti.Combinatorics.Young.SkewTableau

/-!
# Independent flag minor products indexed by tableaux

Each tableau column gives a minor using the entries of that column as
its row indices. In the product of those minors, the diagonal exponent
records the count of every entry in each tableau row. A semistandard
tableau is determined by those counts.
-/

noncomputable section

open TauCeti

namespace QtSelection.LR.Horn

variable {n : ℕ} {μ : YoungDiagram}

theorem tableauColumnHeight_le (h : μ.colLen 0 ≤ n) (j : ℕ) : μ.colLen j ≤ n :=
  (μ.colLen_anti _ _ (Nat.zero_le j)).trans h

/-- The increasing row indices selected from the matrix by a tableau column. -/
def tableauColumnIndex (T : BoundedSSYT n μ) (j : ℕ) (i : Fin (μ.colLen j)) : Fin n :=
  ⟨T.1 i j, T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)⟩

theorem tableauColumnIndex_strictMono (T : BoundedSSYT n μ) (j : ℕ) :
    StrictMono (tableauColumnIndex T j) :=
  fun _ i hi ↦ T.1.col_strict hi (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)

/-- The product of the flag minors attached to the columns of a tableau. -/
def tableauFlagProduct (R : Type*) [CommRing R] (h : μ.colLen 0 ≤ n) (T : BoundedSSYT n μ) :
    MvPolynomial (Fin n × Fin n) R :=
  ∏ j : Fin (μ.rowLen 0), flagPrefixMinor R (tableauColumnHeight_le h j) (tableauColumnIndex T j)

/-- The product of the diagonal monomials of the tableau's column minors. -/
def tableauFlagExponent (h : μ.colLen 0 ≤ n) (T : BoundedSSYT n μ) : Fin n × Fin n →₀ ℕ :=
  ∑ j : Fin (μ.rowLen 0), flagMinorMonomial (tableauColumnHeight_le h j) (tableauColumnIndex T j) 1

private theorem tableauColumnExponent_apply (h : μ.colLen 0 ≤ n) (T : BoundedSSYT n μ) (j : ℕ)
    (a i : Fin n) :
    flagMinorMonomial (tableauColumnHeight_le h j) (tableauColumnIndex T j) 1 (a, i) =
      if i.val < μ.colLen j ∧ T.1 i j = a.val then 1 else 0 := by
  classical
  simp only [flagMinorMonomial, Finsupp.finsetSum_apply, Equiv.Perm.one_apply, Finsupp.single_apply]
  by_cases hi : i.val < μ.colLen j
  · let k : Fin (μ.colLen j) := ⟨i.val, hi⟩
    rw [Finset.sum_eq_single k]
    · have he : (tableauColumnIndex T j k, Fin.castLE (tableauColumnHeight_le h j) k) = (a, i) ↔
          T.1 i j = a.val := by
        constructor
        · intro hpair
          exact congrArg (fun p : Fin n × Fin n ↦ p.1.val) hpair
        · intro ha
          exact Prod.ext (Fin.ext ha) (Fin.ext rfl)
      simp [he, hi]
    · intro l _ hl
      apply ite_eq_right
      intro he
      exact hl (Fin.ext (congrArg (fun p : Fin n × Fin n ↦ p.2.val) he))
    · simp
  · rw [ite_eq_right (fun he ↦ hi he.1)]
    apply Finset.sum_eq_zero
    intro k _
    apply ite_eq_right
    intro he
    have hk : k.val = i.val := congrArg (fun p : Fin n × Fin n ↦ p.2.val) he
    exact hi (hk ▸ k.isLt)

/-- A diagonal exponent is the count of the corresponding letter in a
row of the tableau. -/
theorem tableauFlagExponent_eq_rowCount (h : μ.colLen 0 ≤ n) (T : BoundedSSYT n μ) (a i : Fin n) :
    tableauFlagExponent h T (a, i) =
      ((SkewSemistandardYoungTableau.botEquiv μ).symm T.1).rowCount i.val a.val := by
  classical
  simp only [tableauFlagExponent, Finsupp.finsetSum_apply]
  have hsum : (∑ j : Fin (μ.rowLen 0),
      flagMinorMonomial (tableauColumnHeight_le h j) (tableauColumnIndex T j) 1 (a, i)) =
      ∑ j : Fin (μ.rowLen 0), if i.val < μ.colLen j ∧ T.1 i j = a.val then 1 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ tableauColumnExponent_apply h T j a i
  rw [hsum, Fin.sum_univ_eq_sum_range (fun j ↦ if i.val < μ.colLen j ∧ T.1 i j = a.val then 1 else 0),
    ← Finset.card_filter,
    SemistandardYoungTableau.rowCount_symm_botEquiv]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.mem_iff_lt_rowLen]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.trans_le (μ.rowLen_anti _ _ (Nat.zero_le i.val)), h⟩⟩

/-- Two semistandard tableaux with the same diagonal exponents coincide. -/
theorem tableauFlagExponent_injective (h : μ.colLen 0 ≤ n) : Function.Injective (tableauFlagExponent h) := by
  classical
  intro T U he
  apply Subtype.ext
  apply (SkewSemistandardYoungTableau.botEquiv μ).symm.injective
  apply SkewSemistandardYoungTableau.eq_of_rowCount_eq
  intro i a
  by_cases hi : i < n
  · by_cases ha : a < n
    · have happ := DFunLike.congr_fun he (⟨a, ha⟩, ⟨i, hi⟩)
      simpa only [tableauFlagExponent_eq_rowCount] using happ
    · rw [SemistandardYoungTableau.rowCount_symm_botEquiv,
        SemistandardYoungTableau.rowCount_symm_botEquiv]
      have hn : ∀ V : BoundedSSYT n μ,
          (Finset.range (μ.rowLen i)).filter (fun j ↦ V.1 i j = a) = ∅ := by
        intro V
        apply Finset.filter_eq_empty_iff.mpr
        intro j hj hjval
        exact ha (hjval ▸ V.entry_lt (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj)))
      rw [hn T, hn U]
  · have hrow := h.trans (Nat.le_of_not_gt hi)
    rw [SkewSemistandardYoungTableau.rowCount_eq_zero_of_colLen_le _ hrow,
      SkewSemistandardYoungTableau.rowCount_eq_zero_of_colLen_le _ hrow]

/-- The product of the diagonal monomials is the unique highest-weight
term of a tableau product, and its coefficient is one. -/
theorem tableauFlagProduct_hasMonicLeadingTerm (R : Type*) [CommRing R] (h : μ.colLen 0 ≤ n)
    (T : BoundedSSYT n μ) :
    HasMonicLeadingTerm (flagMinorWeight n) (tableauFlagProduct R h T) (tableauFlagExponent h T) := by
  apply HasMonicLeadingTerm.prod
  intro j _
  exact ⟨coeff_flagPrefixMinor_diagonal _ (tableauColumnIndex_strictMono T j),
    fun _ he hne ↦ flagMinorWeight_lt_of_mem_support _ (tableauColumnIndex_strictMono T j) he hne⟩

/-- The flag minor products indexed by bounded semistandard tableaux
are linearly independent. -/
theorem linearIndependent_tableauFlagProduct (R : Type*) [CommRing R] (h : μ.colLen 0 ≤ n) :
    LinearIndependent R (tableauFlagProduct R h) :=
  linearIndependent_of_monicLeadingTerms (flagMinorWeight n) _ _
    (tableauFlagExponent_injective h) (tableauFlagProduct_hasMonicLeadingTerm R h)

end QtSelection.LR.Horn
