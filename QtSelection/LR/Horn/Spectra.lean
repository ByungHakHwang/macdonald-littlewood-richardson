import Mathlib.Analysis.Matrix.PosDef
import QtSelection.LR.Horn.Inequalities

/-!
# Hermitian realizations of the two-block spectra

The spectra of Hermitian matrices are recorded in decreasing order, including
zero eigenvalues. The trace condition and positivity follow directly from the
spectral theorem. The zero-length block cases have diagonal realizations.
-/

noncomputable section

open scoped ComplexOrder

namespace QtSelection.LR.Horn

/-- The decreasing eigenvalue list of a complex Hermitian matrix. -/
def sortedSpectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : Fin n → ℝ :=
  fun i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

variable {n r₁ r₂ : ℕ}
variable {A B : Matrix (Fin n) (Fin n) ℂ}

theorem sortedSpectrum_antitone (hA : A.IsHermitian) : Antitone (sortedSpectrum hA) :=
  fun _ _ h ↦ hA.eigenvalues₀_antitone h

/-- Match the sorted list indices to the indices used by `Matrix.IsHermitian.eigenvalues`. -/
def spectrumIndex (n : ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

theorem sortedSpectrum_eq_comp (hA : A.IsHermitian) :
    sortedSpectrum hA = hA.eigenvalues ∘ spectrumIndex n := by
  funext i
  simp only [sortedSpectrum, Matrix.IsHermitian.eigenvalues, spectrumIndex, Function.comp_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem posSemidef_iff_sortedSpectrum_nonneg (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ i, 0 ≤ sortedSpectrum hA i := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg, sortedSpectrum_eq_comp]
  constructor
  · intro h i
    exact h (spectrumIndex n i)
  · intro h i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] using h ((spectrumIndex n).symm i)

theorem sortedSpectrum_eq_zero_iff (hA : A.IsHermitian) :
    sortedSpectrum hA = 0 ↔ A = 0 := by
  rw [← hA.eigenvalues_eq_zero_iff, sortedSpectrum_eq_comp]
  constructor
  · intro h
    funext i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] using
      congrFun h ((spectrumIndex n).symm i)
  · intro h
    simp [h]

theorem sortedSpectrum_congr (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    sortedSpectrum hA = sortedSpectrum hB := by
  subst B
  rfl

/-- The real trace is the sum of the decreasing eigenvalue list. -/
theorem trace_re_eq_sum_sortedSpectrum (hA : A.IsHermitian) :
    A.trace.re = ∑ i, sortedSpectrum hA i := by
  rw [hA.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum, sortedSpectrum_eq_comp]
  exact (Equiv.sum_comp (spectrumIndex n) hA.eigenvalues).symm

/-- A Hermitian sum with the indicated sorted spectra. -/
def HermitianSpectra (α β γ : Fin n → ℝ) : Prop :=
  ∃ A B : Matrix (Fin n) (Fin n) ℂ, ∃ (hA : A.IsHermitian) (hB : B.IsHermitian),
    sortedSpectrum hA = α ∧ sortedSpectrum hB = β ∧ sortedSpectrum (hA.add hB) = γ

/-- A positive semidefinite sum with the two input spectra padded by zeros. -/
def TwoBlockSpectra (α : Fin r₁ → ℝ) (β : Fin r₂ → ℝ) (γ : Fin (r₁ + r₂) → ℝ) : Prop :=
  ∃ A B : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℂ, ∃ (hA : A.PosSemidef) (hB : B.PosSemidef),
    sortedSpectrum hA.isHermitian = padSpectrum α ∧
      sortedSpectrum hB.isHermitian = padSpectrum β ∧
      sortedSpectrum (hA.add hB).isHermitian = γ

theorem hermitianSpectra_trace {α β γ : Fin n → ℝ} (h : HermitianSpectra α β γ) :
    TraceCondition α β γ := by
  obtain ⟨A, B, hA, hB, rfl, rfl, rfl⟩ := h
  unfold TraceCondition
  rw [← trace_re_eq_sum_sortedSpectrum, ← trace_re_eq_sum_sortedSpectrum,
    ← trace_re_eq_sum_sortedSpectrum, Matrix.trace_add, Complex.add_re]

theorem hermitianSpectra_comm (α β γ : Fin n → ℝ) :
    HermitianSpectra α β γ ↔ HermitianSpectra β α γ := by
  suffices ∀ (α β : Fin n → ℝ), HermitianSpectra α β γ → HermitianSpectra β α γ from
    ⟨this α β, this β α⟩
  intro α β h
  obtain ⟨A, B, hA, hB, h₁, h₂, h₃⟩ := h
  refine ⟨B, A, hB, hA, h₂, h₁, ?_⟩
  exact (sortedSpectrum_congr (add_comm B A) _ _).trans h₃

theorem hermitianSpectra_of_twoBlockSpectra {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ}
    {γ : Fin (r₁ + r₂) → ℝ} (h : TwoBlockSpectra α β γ) :
    HermitianSpectra (padSpectrum α) (padSpectrum β) γ := by
  obtain ⟨A, B, hA, hB, h₁, h₂, h₃⟩ := h
  exact ⟨A, B, hA.isHermitian, hB.isHermitian, h₁, h₂, h₃⟩

/-- Nonnegative Hermitian input spectra already give positive semidefinite inputs. -/
theorem twoBlockSpectra_iff_hermitian {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ}
    {γ : Fin (r₁ + r₂) → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) :
    TwoBlockSpectra α β γ ↔ HermitianSpectra (padSpectrum α) (padSpectrum β) γ := by
  refine ⟨hermitianSpectra_of_twoBlockSpectra, ?_⟩
  · rintro ⟨A, B, hA, hB, h₁, h₂, h₃⟩
    have hAp := (posSemidef_iff_sortedSpectrum_nonneg hA).2 (h₁ ▸ padSpectrum_nonneg α hα)
    have hBp := (posSemidef_iff_sortedSpectrum_nonneg hB).2 (h₂ ▸ padSpectrum_nonneg β hβ)
    exact ⟨A, B, hAp, hBp, h₁, h₂, h₃⟩

theorem twoBlockSpectra_trace {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ}
    {γ : Fin (r₁ + r₂) → ℝ} (h : TwoBlockSpectra α β γ) : TraceCondition α β γ := by
  have hTrace := hermitianSpectra_trace (hermitianSpectra_of_twoBlockSpectra h)
  unfold TraceCondition at hTrace ⊢
  rwa [sum_padSpectrum (Nat.le_add_right r₁ r₂),
    sum_padSpectrum (Nat.le_add_left r₂ r₁)] at hTrace

/-- A diagonal real matrix is Hermitian over the complex numbers. -/
theorem isHermitian_diagonal_ofReal (α : Fin n → ℝ) :
    (Matrix.diagonal fun i ↦ (α i : ℂ)).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  simp only [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]

/-- A diagonal matrix with decreasing real entries has those entries as its sorted spectrum. -/
theorem sortedSpectrum_diagonal (α : Fin n → ℝ) (hα : Antitone α) :
    sortedSpectrum (isHermitian_diagonal_ofReal α) = α := by
  have hRoots : (Matrix.diagonal fun i ↦ (α i : ℂ)).charpoly.roots =
      Finset.univ.val.map (fun i ↦ (α i : ℂ)) := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hSort := (isHermitian_diagonal_ofReal α).sort_roots_charpoly_eq_eigenvalues₀
  rw [hRoots] at hSort
  have hMap : ((Finset.univ : Finset (Fin n)).val.map (fun i ↦ (α i : ℂ))).map
      (RCLike.re : ℂ → ℝ) = Finset.univ.val.map α := by
    rw [Multiset.map_map]
    rfl
  rw [hMap] at hSort
  simp only [Fin.univ_val_map, Multiset.coe_sort] at hSort
  have hSorted : (List.ofFn α).Pairwise (fun x y => decide (x ≥ y) = true) := by
    simpa only [decide_eq_true_eq] using List.sortedGE_iff_pairwise.mp hα.sortedGE_ofFn
  rw [List.mergeSort_of_pairwise hSorted] at hSort
  rw [List.ofFn_congr (Fintype.card_fin n)] at hSort
  exact (List.ofFn_inj.mp hSort).symm

/-- A Hermitian summand with zero spectrum is the zero matrix. -/
theorem hermitianSpectra_zero_right_iff {α γ : Fin n → ℝ} :
    HermitianSpectra α 0 γ ↔ Antitone α ∧ γ = α := by
  constructor
  · rintro ⟨A, B, hA, hB, rfl, h₂, h₃⟩
    have hBzero := (sortedSpectrum_eq_zero_iff hB).1 h₂
    subst B
    refine ⟨sortedSpectrum_antitone hA, h₃.symm.trans ?_⟩
    congr 1
    exact add_zero A
  · rintro ⟨hα, hγ⟩
    subst γ
    let A := Matrix.diagonal fun i ↦ (α i : ℂ)
    have hA := isHermitian_diagonal_ofReal α
    have hZero := Matrix.isHermitian_zero (n := Fin n) (α := ℂ)
    have hα' := sortedSpectrum_diagonal α hα
    refine ⟨A, 0, hA, hZero, hα', (sortedSpectrum_eq_zero_iff hZero).2 rfl, ?_⟩
    exact (sortedSpectrum_congr (add_zero A) _ hA).trans hα'

/-- All three lists realized by a positive semidefinite sum are nonnegative. -/
theorem twoBlockSpectra_nonnegative {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ}
    {γ : Fin (r₁ + r₂) → ℝ} (h : TwoBlockSpectra α β γ) :
    (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧ ∀ k, 0 ≤ γ k := by
  obtain ⟨A, B, hA, hB, h₁, h₂, h₃⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi := (posSemidef_iff_sortedSpectrum_nonneg hA.isHermitian).1 hA (Fin.castAdd r₂ i)
    simpa only [h₁, padSpectrum_castAdd] using hi
  · intro i
    have hi := (posSemidef_iff_sortedSpectrum_nonneg hB.isHermitian).1 hB
      (Fin.castLE (Nat.le_add_left r₂ r₁) i)
    simpa [h₂, padSpectrum, i.isLt] using hi
  · rw [← h₃]
    exact (posSemidef_iff_sortedSpectrum_nonneg (hA.add hB).isHermitian).1 (hA.add hB)

private theorem padSpectrum_empty {m : ℕ} (f : Fin 0 → ℝ) :
    padSpectrum (n := m) f = 0 := by
  ext i
  simp [padSpectrum]

/-- When the second block is empty the output must equal the first list. -/
theorem twoBlockSpectra_zero_right_iff (α : Fin n → ℝ) (β : Fin 0 → ℝ)
    (γ : Fin (n + 0) → ℝ) :
    TwoBlockSpectra α β γ ↔ Antitone α ∧ (∀ i, 0 ≤ α i) ∧ γ = α := by
  have he : padSpectrum (n := n + 0) β = 0 := padSpectrum_empty β
  have hs : padSpectrum (n := n + 0) α = α := funext (padSpectrum_same α)
  constructor
  · intro h
    have hHerm := hermitianSpectra_of_twoBlockSpectra h
    rw [hs, he, hermitianSpectra_zero_right_iff] at hHerm
    exact ⟨hHerm.1, (twoBlockSpectra_nonnegative h).1, hHerm.2⟩
  · rintro ⟨hα, hPos, hγ⟩
    apply (twoBlockSpectra_iff_hermitian hPos (fun j ↦ j.elim0)).2
    rw [hs, he, hermitianSpectra_zero_right_iff]
    exact ⟨hα, hγ⟩

private theorem padSpectrum_zero_add (β : Fin n → ℝ) :
    padSpectrum (n := 0 + n) β = β ∘ Fin.cast (Nat.zero_add n) := by
  ext i
  have hi : i.val < n := by simpa using i.isLt
  simp only [Function.comp_apply, padSpectrum, dite_eq_left hi]
  rfl

private theorem antitone_padSpectrum_zero_add_iff (β : Fin n → ℝ) :
    Antitone (padSpectrum (n := 0 + n) β) ↔ Antitone β := by
  rw [padSpectrum_zero_add]
  constructor
  · intro h i j hij
    exact h (a := Fin.cast (Nat.zero_add n).symm i) (b := Fin.cast (Nat.zero_add n).symm j) hij
  · intro h i j hij
    exact h hij

/-- When the first block is empty the output must equal the second list with its length cast. -/
theorem twoBlockSpectra_zero_left_iff (α : Fin 0 → ℝ) (β : Fin n → ℝ)
    (γ : Fin (0 + n) → ℝ) :
    TwoBlockSpectra α β γ ↔ Antitone β ∧ (∀ i, 0 ≤ β i) ∧
      γ = β ∘ Fin.cast (Nat.zero_add n) := by
  have he : padSpectrum (n := 0 + n) α = 0 := padSpectrum_empty α
  constructor
  · intro h
    have hHerm := hermitianSpectra_of_twoBlockSpectra h
    rw [he, hermitianSpectra_comm, hermitianSpectra_zero_right_iff,
      antitone_padSpectrum_zero_add_iff, padSpectrum_zero_add] at hHerm
    exact ⟨hHerm.1, (twoBlockSpectra_nonnegative h).2.1, hHerm.2⟩
  · rintro ⟨hβ, hPos, hγ⟩
    apply (twoBlockSpectra_iff_hermitian (fun i ↦ i.elim0) hPos).2
    rw [he, hermitianSpectra_comm, hermitianSpectra_zero_right_iff,
      antitone_padSpectrum_zero_add_iff, padSpectrum_zero_add]
    exact ⟨hβ, hγ⟩

theorem sortedSpectrum_eq_of_charpoly_eq (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A.charpoly = B.charpoly) : sortedSpectrum hA = sortedSpectrum hB := by
  simp only [sortedSpectrum_eq_comp]
  rw [(hA.eigenvalues_eq_eigenvalues_iff hB).2 h]

private theorem isSelfAdjoint_ofReal (c : ℝ) : IsSelfAdjoint (c : ℂ) := by
  simp only [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]

/-- Multiplication by a nonnegative scalar preserves the ordering of the eigenvalues. -/
theorem sortedSpectrum_smul (hA : A.IsHermitian) (c : ℝ) (hc : 0 ≤ c) :
    sortedSpectrum (hA.smul (isSelfAdjoint_ofReal c)) = fun i ↦ c * sortedSpectrum hA i := by
  let d : Fin n → ℝ := fun i ↦ c * hA.eigenvalues i
  let dSorted : Fin n → ℝ := fun i ↦ c * sortedSpectrum hA i
  have hdSorted : Antitone dSorted := fun i j hij ↦
    mul_le_mul_of_nonneg_left (sortedSpectrum_antitone hA hij) hc
  have hConj : (c : ℂ) • A =
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal fun i ↦ (d i : ℂ)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_smul, ← Matrix.diagonal_smul]
    congr 2
    funext i
    exact (Complex.ofReal_mul c (hA.eigenvalues i)).symm
  have hPoly : ((c : ℂ) • A).charpoly = (Matrix.diagonal fun i ↦ (dSorted i : ℂ)).charpoly := by
    rw [hConj, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp only [Unitary.coe_star_mul_self, one_mul, Matrix.charpoly_diagonal]
    have hd : dSorted = d ∘ spectrumIndex n := by
      funext i
      simp only [dSorted, d, sortedSpectrum_eq_comp, Function.comp_apply]
    rw [hd]
    exact (Equiv.prod_comp (spectrumIndex n)
      (fun i ↦ Polynomial.X - Polynomial.C (d i : ℂ))).symm
  exact (sortedSpectrum_eq_of_charpoly_eq _ (isHermitian_diagonal_ofReal dSorted) hPoly).trans
    (sortedSpectrum_diagonal dSorted hdSorted)

/-- Simultaneously scale a Hermitian realization by a nonnegative real scalar. -/
theorem hermitianSpectra_smul {α β γ : Fin n → ℝ} (h : HermitianSpectra α β γ) {c : ℝ}
    (hc : 0 ≤ c) : HermitianSpectra (fun i ↦ c * α i) (fun i ↦ c * β i) (fun i ↦ c * γ i) := by
  obtain ⟨A, B, hA, hB, h₁, h₂, h₃⟩ := h
  refine ⟨(c : ℂ) • A, (c : ℂ) • B, hA.smul (isSelfAdjoint_ofReal c),
    hB.smul (isSelfAdjoint_ofReal c), ?_, ?_, ?_⟩
  · rw [sortedSpectrum_smul hA c hc, h₁]
  · rw [sortedSpectrum_smul hB c hc, h₂]
  · calc
      _ = sortedSpectrum ((hA.add hB).smul (isSelfAdjoint_ofReal c)) :=
        sortedSpectrum_congr (smul_add (c : ℂ) A B).symm _ _
      _ = _ := by rw [sortedSpectrum_smul (hA.add hB) c hc, h₃]

/-- Simultaneously scale a two-block positive semidefinite realization. -/
theorem twoBlockSpectra_smul {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ}
    {γ : Fin (r₁ + r₂) → ℝ} (h : TwoBlockSpectra α β γ) {c : ℝ} (hc : 0 ≤ c) :
    TwoBlockSpectra (fun i ↦ c * α i) (fun i ↦ c * β i) (fun i ↦ c * γ i) := by
  obtain ⟨hα, hβ, _⟩ := twoBlockSpectra_nonnegative h
  apply (twoBlockSpectra_iff_hermitian (fun i ↦ mul_nonneg hc (hα i))
    (fun i ↦ mul_nonneg hc (hβ i))).2
  rw [padSpectrum_mul, padSpectrum_mul]
  exact hermitianSpectra_smul (hermitianSpectra_of_twoBlockSpectra h) hc

end QtSelection.LR.Horn
