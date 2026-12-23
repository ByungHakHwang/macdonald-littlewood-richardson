import QtSelection.LR.Horn.Spectra.SpectralPluckerTensorMinimum

/-!
# The matrix action on repeated Plücker coordinates

Compound matrices act on the maximal minors of a frame. The product over
repeated frames gives the induced tensor action and describes the orbit
whose norm is minimized by a balanced Hermitian eigenflag.
-/

noncomputable section

open Matrix
open scoped Matrix Topology

namespace QtSelection.LR.Horn

variable {m : Type*} [LinearOrder m]

/-- The compound matrix whose ((S,T)) entry is the corresponding minor of (G). -/
def pluckerCompoundMatrix (r : ℕ) (G : Matrix m m ℂ) :
    Matrix (Set.powersetCard m r) (Set.powersetCard m r) ℂ :=
  Matrix.of fun s t ↦
    (G.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
      (Set.powersetCard.ofFinEmbEquiv.symm t)).det

theorem pluckerCompoundMatrix_one (r : ℕ) :
    pluckerCompoundMatrix r (1 : Matrix m m ℂ) = 1 := by
  ext s t
  by_cases h : s = t
  · subst t
    rw [pluckerCompoundMatrix, Matrix.of_apply,
      Matrix.submatrix_one _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective, Matrix.det_one,
      Matrix.one_apply_eq]
  · rw [pluckerCompoundMatrix, Matrix.of_apply, Matrix.one_apply_ne h]
    obtain ⟨x, hxs, hxt⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s t).mp h
    rw [← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hxs hxt
    obtain ⟨i, rfl⟩ := hxs
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ?_
    exact Matrix.one_apply_ne (fun he ↦ hxt ⟨j, he.symm⟩)

variable [Fintype m]

theorem pluckerCompoundMatrix_mul (r : ℕ) (G H : Matrix m m ℂ) :
    pluckerCompoundMatrix r (G * H) = pluckerCompoundMatrix r G * pluckerCompoundMatrix r H := by
  ext s t
  let es := Set.powersetCard.ofFinEmbEquiv.symm s
  let et := Set.powersetCard.ofFinEmbEquiv.symm t
  change ((G * H).submatrix es et).det = _
  rw [Matrix.submatrix_mul G H es id et Function.bijective_id, det_rectangular_mul_eq_sum_minors,
    Matrix.mul_apply]
  simp only [pluckerCompoundMatrix, Matrix.of_apply, Matrix.submatrix_submatrix,
    Function.comp_id, Function.id_comp, es, et]

theorem pluckerCompoundMatrix_mulVec_frame {r : ℕ} (G : Matrix m m ℂ) (B : Matrix m (Fin r) ℂ)
    (s : Set.powersetCard m r) :
    (pluckerCompoundMatrix r G *ᵥ
      fun t ↦ (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm t) id).det) s =
    ((G * B).submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
  let es := Set.powersetCard.ofFinEmbEquiv.symm s
  change _ = ((G * B).submatrix es id).det
  rw [Matrix.submatrix_mul G B es id id Function.bijective_id, det_rectangular_mul_eq_sum_minors]
  simp only [pluckerCompoundMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_submatrix, Matrix.submatrix_id_id, Function.comp_id, Function.id_comp, es]

variable {ι : Type*} [Fintype ι] {r N : ι → ℕ}

/-- The determinant-coordinate action of a matrix on repeated frames. -/
def pluckerTensorMatrix (r N : ι → ℕ) (G : Matrix m m ℂ) :
    Matrix (PluckerTensorIndex m r N) (PluckerTensorIndex m r N) ℂ :=
  Matrix.of fun x y ↦ ∏ p : Σ s, Fin (N s), pluckerCompoundMatrix (r p.1) G (x p) (y p)

omit [Fintype m] in
theorem pluckerTensorMatrix_one [DecidableEq ι] (r N : ι → ℕ) :
    pluckerTensorMatrix r N (1 : Matrix m m ℂ) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [pluckerTensorMatrix, pluckerCompoundMatrix_one]
  · obtain ⟨p, hp⟩ : ∃ p, x p ≠ y p := by
      by_contra! hforall
      exact h (funext hforall)
    rw [Matrix.one_apply_ne h, pluckerTensorMatrix, Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    rw [pluckerCompoundMatrix_one, Matrix.one_apply_ne hp]

theorem pluckerTensorMatrix_mul [DecidableEq ι] (r N : ι → ℕ) (G H : Matrix m m ℂ) :
    pluckerTensorMatrix r N (G * H) = pluckerTensorMatrix r N G * pluckerTensorMatrix r N H := by
  classical
  ext x y
  simp only [pluckerTensorMatrix, Matrix.of_apply, pluckerCompoundMatrix_mul, Matrix.mul_apply]
  simp only [← Finset.prod_mul_distrib]
  exact Fintype.prod_sum fun p s ↦
    pluckerCompoundMatrix (r p.1) G (x p) s * pluckerCompoundMatrix (r p.1) H s (y p)

theorem pluckerTensorMatrix_mulVec [DecidableEq ι] (B : ∀ s, Matrix m (Fin (r s)) ℂ)
    (N : ι → ℕ) (G : Matrix m m ℂ) :
    pluckerTensorMatrix r N G *ᵥ pluckerTensorCoordinate B N =
      pluckerTensorCoordinate (fun s ↦ G * B s) N := by
  classical
  funext x
  simp only [pluckerTensorMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct, pluckerTensorCoordinate]
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : Σ s, Fin (N s)) t ↦ pluckerCompoundMatrix (r p.1) G (x p) t *
      ((B p.1).submatrix (Set.powersetCard.ofFinEmbEquiv.symm t) id).det)]
  exact Finset.prod_congr rfl fun p _ ↦ pluckerCompoundMatrix_mulVec_frame G (B p.1) (x p)

/-- Zero is excluded from the Euclidean closure of the determinant-one
orbit of the Plücker tensor of a balanced eigenflag with integer spectral gaps. -/
theorem zero_not_mem_closure_spectralPluckerTensor_orbit {n : ℕ} [DecidableEq ι]
    (M : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hM : ∀ s, (M s).IsHermitian)
    (hZero : ∑ s, M s = 0) (N : ι × Fin n → ℕ)
    (hN : ∀ p, (N p : ℝ) = spectralGapWeight (hM p.1) p.2) :
    0 ∉ closure {z | ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      G.det = 1 ∧ pluckerTensorMatrix (fun p : ι × Fin n ↦ p.2.val + 1) N G *ᵥ
        pluckerTensorCoordinate (fun p ↦ spectralPrefixFrame (hM p.1) p.2) N = z} := by
  let K := PluckerTensorIndex (Fin (n + 1)) (fun p : ι × Fin n ↦ p.2.val + 1) N
  let E : Set (K → ℂ) := {z | 1 ≤ ∑ x, ‖z x‖ ^ 2}
  suffices hSub : closure {z | ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      G.det = 1 ∧ pluckerTensorMatrix (fun p : ι × Fin n ↦ p.2.val + 1) N G *ᵥ
        pluckerTensorCoordinate (fun p ↦ spectralPrefixFrame (hM p.1) p.2) N = z} ⊆ E by
    intro h
    have hz := hSub h
    change (1 : ℝ) ≤ ∑ x : K, ‖(0 : K → ℂ) x‖ ^ 2 at hz
    exact (not_le_of_gt zero_lt_one) (by simpa using hz)
  apply closure_minimal _ (isClosed_le continuous_const ?_)
  · rintro z ⟨G, hG, rfl⟩
    change 1 ≤ ∑ x, ‖(pluckerTensorMatrix _ N G *ᵥ pluckerTensorCoordinate _ N) x‖ ^ 2
    rw [pluckerTensorMatrix_mulVec]
    exact one_le_sum_sq_spectralPluckerTensor M hM hZero N hN G hG
  · exact continuous_finsetSum _ fun x _ ↦ (continuous_apply x).norm.pow 2

end QtSelection.LR.Horn
