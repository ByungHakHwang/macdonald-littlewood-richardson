import QtSelection.LR.Horn.Spectra
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Closedness of the spectral realization relations

A Hermitian realization can be recorded using an ordered spectrum and a
unitary matrix for each summand and its sum. The matrix equality is closed
and forgetting the unitary matrices is a closed map by compactness.
-/

noncomputable section

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem norm_unitary_entry_le_one {n : ℕ} (U : unitary (Square n)) (i j : Fin n) :
    ‖(U : Square n) i j‖ ≤ 1 := by
  have hEntry := congrFun (congrFun (Unitary.coe_star_mul_self U) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply_eq,
    ← Complex.normSq_eq_conj_mul_self] at hEntry
  have hColumn := congrArg Complex.re hEntry
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hColumn
  have hTerm := Finset.single_le_sum
    (f := fun k ↦ Complex.normSq ((U : Square n) k j))
    (fun k (_ : k ∈ Finset.univ) ↦ Complex.normSq_nonneg ((U : Square n) k j))
    (Finset.mem_univ i)
  rw [hColumn, Complex.normSq_eq_norm_sq] at hTerm
  nlinarith [norm_nonneg ((U : Square n) i j)]

private theorem compactSpace_unitary (n : ℕ) : CompactSpace (unitary (Square n)) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary ?_
  intro A hA i j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_unitary_entry_le_one (⟨A, hA⟩ : unitary (Square n)) i j

/-- A Hermitian matrix with the specified eigenvalue list in the given unitary frame. -/
def conjugateSpectrum {n : ℕ} (s : Fin n → ℝ) (U : unitary (Square n)) : Square n :=
  Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun i ↦ (s ((spectrumIndex n).symm i) : ℂ))

/-- The spectral theorem in the index order used by sorted spectra. -/
theorem matrix_eq_conjugateSpectrum {n : ℕ} {A : Square n} (hA : A.IsHermitian)
    {s : Fin n → ℝ} (hs : sortedSpectrum hA = s) :
    A = conjugateSpectrum s hA.eigenvectorUnitary := by
  have hd : s ∘ (spectrumIndex n).symm = hA.eigenvalues := by
    rw [← hs, sortedSpectrum_eq_comp]
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  unfold conjugateSpectrum
  change A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
    (Matrix.diagonal (Complex.ofReal ∘ (s ∘ (spectrumIndex n).symm)))
  rw [hd]
  exact hA.spectral_theorem

/-- The matrix constructed from a real spectrum in a unitary frame is Hermitian. -/
theorem conjugateSpectrum_isHermitian {n : ℕ} (s : Fin n → ℝ)
    (U : unitary (Square n)) : (conjugateSpectrum s U).IsHermitian := by
  change IsSelfAdjoint (Unitary.conjStarAlgAut ℂ _ U
    (Matrix.diagonal fun i ↦ (s ((spectrumIndex n).symm i) : ℂ)))
  rw [isSelfAdjoint_iff, ← map_star]
  rw [show star (Matrix.diagonal fun i ↦ (s ((spectrumIndex n).symm i) : ℂ)) = _ from
      (isHermitian_diagonal_ofReal (s ∘ (spectrumIndex n).symm)).eq]
  rfl

/-- A decreasing list is the sorted spectrum of its Hermitian realization in any unitary frame. -/
theorem sortedSpectrum_conjugateSpectrum {n : ℕ} (s : Fin n → ℝ) (hs : Antitone s)
    (U : unitary (Square n)) : sortedSpectrum (conjugateSpectrum_isHermitian s U) = s := by
  have hCharpoly : (conjugateSpectrum s U).charpoly =
      (Matrix.diagonal fun i ↦ (s i : ℂ)).charpoly := by
    rw [conjugateSpectrum, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp only [Unitary.coe_star_mul_self, one_mul, Matrix.charpoly_diagonal]
    exact Equiv.prod_comp (spectrumIndex n).symm (fun i ↦ Polynomial.X - Polynomial.C (s i : ℂ))
  exact (sortedSpectrum_eq_of_charpoly_eq _ _ hCharpoly).trans (sortedSpectrum_diagonal s hs)

/-- The Hermitian matrix in a unitary frame varies continuously with both arguments. -/
theorem continuous_conjugateSpectrum {n : ℕ} {X : Type*} [TopologicalSpace X]
    {s : X → Fin n → ℝ} {u : X → unitary (Square n)} (hs : Continuous s) (hu : Continuous u) :
    Continuous (fun x ↦ conjugateSpectrum (s x) (u x)) := by
  have hu' : Continuous (fun x ↦ (u x : Square n)) := continuous_subtype_val.comp hu
  have hDiag : Continuous (fun x ↦ Matrix.diagonal fun i ↦ (s x ((spectrumIndex n).symm i) : ℂ)) := by
    apply continuous_matrix
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp ((continuous_apply _).comp hs)
    · simpa only [Matrix.diagonal_apply_ne _ hij] using
        (continuous_const : Continuous (fun _ : X ↦ (0 : ℂ)))
  simp only [conjugateSpectrum, Unitary.conjStarAlgAut_apply]
  exact (hu'.mul hDiag).mul hu'.star

/-- The triples of sorted spectra arising from a complex Hermitian sum form a closed set. -/
theorem isClosed_hermitianSpectra (n : ℕ) :
    IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
      HermitianSpectra p.1 p.2.1 p.2.2} := by
  let _ : CompactSpace (unitary (Square n)) := compactSpace_unitary n
  let T := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)
  let U := unitary (Square n) × unitary (Square n) × unitary (Square n)
  let S : Set (T × U) := {p | Antitone p.1.1 ∧ Antitone p.1.2.1 ∧ Antitone p.1.2.2 ∧
    conjugateSpectrum p.1.1 p.2.1 + conjugateSpectrum p.1.2.1 p.2.2.1 =
      conjugateSpectrum p.1.2.2 p.2.2.2}
  have hS : IsClosed S := by
    have h₁ : IsClosed {p : T × U | Antitone p.1.1} :=
      isClosed_antitone.preimage continuous_fst.fst
    have h₂ : IsClosed {p : T × U | Antitone p.1.2.1} :=
      isClosed_antitone.preimage continuous_fst.snd.fst
    have h₃ : IsClosed {p : T × U | Antitone p.1.2.2} :=
      isClosed_antitone.preimage continuous_fst.snd.snd
    have hSum : IsClosed {p : T × U |
        conjugateSpectrum p.1.1 p.2.1 + conjugateSpectrum p.1.2.1 p.2.2.1 =
          conjugateSpectrum p.1.2.2 p.2.2.2} :=
      isClosed_eq ((continuous_conjugateSpectrum continuous_fst.fst continuous_snd.fst).add
        (continuous_conjugateSpectrum continuous_fst.snd.fst continuous_snd.snd.fst))
        (continuous_conjugateSpectrum continuous_fst.snd.snd continuous_snd.snd.snd)
    exact h₁.inter (h₂.inter (h₃.inter hSum))
  convert isClosedMap_fst_of_compactSpace S hS using 1
  ext x
  constructor
  · intro hx
    rcases hx with ⟨A, B, hA, hB, hα, hβ, hγ⟩
    refine ⟨⟨x, hA.eigenvectorUnitary, hB.eigenvectorUnitary, (hA.add hB).eigenvectorUnitary⟩, ?_, rfl⟩
    refine ⟨hα ▸ sortedSpectrum_antitone hA, hβ ▸ sortedSpectrum_antitone hB,
      hγ ▸ sortedSpectrum_antitone (hA.add hB), ?_⟩
    rw [← matrix_eq_conjugateSpectrum hA hα, ← matrix_eq_conjugateSpectrum hB hβ,
      ← matrix_eq_conjugateSpectrum (hA.add hB) hγ]
  · rintro ⟨⟨y, u, v, w⟩, hMem, hy⟩
    change y = x at hy
    subst y
    obtain ⟨ha, hb, hc, he⟩ := hMem
    let A := conjugateSpectrum x.1 u
    let B := conjugateSpectrum x.2.1 v
    let C := conjugateSpectrum x.2.2 w
    have hA : A.IsHermitian := conjugateSpectrum_isHermitian _ _
    have hB : B.IsHermitian := conjugateSpectrum_isHermitian _ _
    have hC : C.IsHermitian := conjugateSpectrum_isHermitian _ _
    exact ⟨A, B, hA, hB, sortedSpectrum_conjugateSpectrum _ ha u,
      sortedSpectrum_conjugateSpectrum _ hb v,
      (sortedSpectrum_congr he (hA.add hB) hC).trans (sortedSpectrum_conjugateSpectrum _ hc w)⟩

private theorem continuous_padSpectrum (g n : ℕ) :
    Continuous (padSpectrum : (Fin g → ℝ) → Fin n → ℝ) := by
  apply continuous_pi
  intro i
  by_cases hi : i.val < g
  · simpa only [padSpectrum, dite_eq_left hi] using
      (continuous_apply (⟨i.val, hi⟩ : Fin g) : Continuous (fun α : Fin g → ℝ ↦ α ⟨i.val, hi⟩))
  · simpa only [padSpectrum, dite_eq_right hi] using
      (continuous_const : Continuous (fun _ : Fin g → ℝ ↦ (0 : ℝ)))

/-- The zero-padded positive semidefinite realization relation is closed. -/
theorem isClosed_twoBlockSpectra (r₁ r₂ : ℕ) :
    IsClosed {p : (Fin r₁ → ℝ) × (Fin r₂ → ℝ) × (Fin (r₁ + r₂) → ℝ) |
      TwoBlockSpectra p.1 p.2.1 p.2.2} := by
  let T := (Fin r₁ → ℝ) × (Fin r₂ → ℝ) × (Fin (r₁ + r₂) → ℝ)
  have hpCont : Continuous (fun p : T ↦
      ((padSpectrum p.1 : Fin (r₁ + r₂) → ℝ), (padSpectrum p.2.1 : Fin (r₁ + r₂) → ℝ), p.2.2)) :=
    ((continuous_padSpectrum r₁ (r₁ + r₂)).comp continuous_fst).prodMk
      (((continuous_padSpectrum r₂ (r₁ + r₂)).comp continuous_snd.fst).prodMk continuous_snd.snd)
  have hHerm : IsClosed {p : T | HermitianSpectra (padSpectrum p.1) (padSpectrum p.2.1) p.2.2} :=
    (isClosed_hermitianSpectra (r₁ + r₂)).preimage hpCont
  have hα : IsClosed {p : T | ∀ i, 0 ≤ p.1 i} := by
    rw [show {p : T | ∀ i, 0 ≤ p.1 i} = ⋂ i, {p : T | 0 ≤ p.1 i} from by ext p; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
  have hβ : IsClosed {p : T | ∀ i, 0 ≤ p.2.1 i} := by
    rw [show {p : T | ∀ i, 0 ≤ p.2.1 i} = ⋂ i, {p : T | 0 ≤ p.2.1 i} from by ext p; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const ((continuous_apply i).comp continuous_snd.fst)
  convert hα.inter (hβ.inter hHerm) using 1
  ext p
  change TwoBlockSpectra p.1 p.2.1 p.2.2 ↔
    (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2.1 j) ∧
      HermitianSpectra (padSpectrum p.1) (padSpectrum p.2.1) p.2.2
  constructor
  · intro h
    obtain ⟨hα, hβ, _⟩ := twoBlockSpectra_nonnegative h
    exact ⟨hα, hβ, hermitianSpectra_of_twoBlockSpectra h⟩
  · rintro ⟨hα, hβ, hHerm⟩
    exact (twoBlockSpectra_iff_hermitian hα hβ).2 hHerm

end QtSelection.LR.Horn
