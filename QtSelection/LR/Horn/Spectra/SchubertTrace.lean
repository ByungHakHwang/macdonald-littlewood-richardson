import QtSelection.LR.Horn.Spectra.Weyl

/-!
# Sums of Rayleigh bounds on a common subspace

The trace of a compressed matrix is the sum of its quadratic form on
any orthonormal basis of the subspace. Three bases adapted to the
respective eigenvector flags therefore imply the associated Horn
inequality. The incidence of the flags is an explicit hypothesis.
-/

noncomputable section

open scoped InnerProductSpace

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- Restrict a matrix to a subspace and orthogonally project its values
back to the same subspace. -/
def compressTo (A : Matrix (Fin n) (Fin n) ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : W →ₗ[ℂ] W :=
  W.orthogonalProjectionOnto.toLinearMap.comp (A.toEuclideanLin.comp W.subtype)

/-- The real trace of a compression computes the sum of the ambient
quadratic form over any orthonormal basis of the subspace. -/
theorem re_trace_compressTo_eq_sum_quadForm (A : Matrix (Fin n) (Fin n) ℂ)
    {W : Submodule ℂ (EuclideanSpace ℂ (Fin n))} {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ W) :
    (LinearMap.trace ℂ W (compressTo A W)).re = ∑ i, quadForm A (e i : EuclideanSpace ℂ (Fin n)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ e.toBasis, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (e.repr (compressTo A W (e i)) i).re = _
  rw [e.repr_apply_apply]
  change (⟪e i, W.orthogonalProjectionOnto (A.toEuclideanLin (e i : EuclideanSpace ℂ (Fin n)))⟫_ℂ).re = _
  rw [W.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

/-- Sums of a quadratic form over two orthonormal bases of the same
subspace agree, even when the bases have different index types. -/
theorem sum_quadForm_eq_of_bases (A : Matrix (Fin n) (Fin n) ℂ)
    {W : Submodule ℂ (EuclideanSpace ℂ (Fin n))} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℂ W) (f : OrthonormalBasis κ ℂ W) :
    (∑ i, quadForm A (e i : EuclideanSpace ℂ (Fin n))) =
      ∑ j, quadForm A (f j : EuclideanSpace ℂ (Fin n)) :=
  (re_trace_compressTo_eq_sum_quadForm A e).symm.trans
    (re_trace_compressTo_eq_sum_quadForm A f)

/-- Three orthonormal bases of the same subspace, with upper bounds for
the two input forms and lower bounds for the sum form, give the sum
inequality. -/
theorem sum_le_sum_add_of_rayleigh_bounds (A B : Matrix (Fin n) (Fin n) ℂ)
    {W : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    {ι κ ζ : Type*} [Fintype ι] [Fintype κ] [Fintype ζ]
    (eA : OrthonormalBasis ι ℂ W) (eB : OrthonormalBasis κ ℂ W) (eC : OrthonormalBasis ζ ℂ W)
    (α : ι → ℝ) (β : κ → ℝ) (γ : ζ → ℝ)
    (hA : ∀ i, quadForm A (eA i : EuclideanSpace ℂ (Fin n)) ≤ α i)
    (hB : ∀ j, quadForm B (eB j : EuclideanSpace ℂ (Fin n)) ≤ β j)
    (hC : ∀ k, γ k ≤ quadForm (A + B) (eC k : EuclideanSpace ℂ (Fin n))) :
    (∑ k, γ k) ≤ (∑ i, α i) + ∑ j, β j := by
  calc
    _ ≤ ∑ k, quadForm (A + B) (eC k : EuclideanSpace ℂ (Fin n)) :=
      Finset.sum_le_sum fun k _ ↦ hC k
    _ = (∑ i, quadForm A (eA i : EuclideanSpace ℂ (Fin n))) +
        ∑ j, quadForm B (eB j : EuclideanSpace ℂ (Fin n)) := by
      simp_rw [quadForm_add, Finset.sum_add_distrib]
      rw [sum_quadForm_eq_of_bases A eC eA, sum_quadForm_eq_of_bases B eC eB]
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun i _ ↦ hA i) (Finset.sum_le_sum fun j _ ↦ hB j)

/-- A common subspace with bases adapted to the two input tail flags
and the output initial flag implies the corresponding classical Horn
inequality. -/
theorem classical_sum_le_of_spectralSubspace_bases
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (U V L : Finset (Fin n)) {W : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (eA : OrthonormalBasis U ℂ W) (eB : OrthonormalBasis V ℂ W) (eC : OrthonormalBasis L ℂ W)
    (hFlagA : ∀ i : U, (eA i : EuclideanSpace ℂ (Fin n)) ∈ spectralSubspace hA (Finset.Ici i.val))
    (hFlagB : ∀ j : V, (eB j : EuclideanSpace ℂ (Fin n)) ∈ spectralSubspace hB (Finset.Ici j.val))
    (hFlagC : ∀ k : L, (eC k : EuclideanSpace ℂ (Fin n)) ∈
      spectralSubspace (hA.add hB) (Finset.Iic k.val)) :
    (∑ k ∈ L, sortedSpectrum (hA.add hB) k) ≤
      (∑ i ∈ U, sortedSpectrum hA i) + ∑ j ∈ V, sortedSpectrum hB j := by
  have hUpperA (i : U) : quadForm A (eA i : EuclideanSpace ℂ (Fin n)) ≤ sortedSpectrum hA i.val := by
    have hBound := quadForm_le_on_spectralSubspace hA (hFlagA i)
      (fun a ha ↦ sortedSpectrum_antitone hA (Finset.mem_Ici.mp ha))
    have hNorm : ‖(eA i : EuclideanSpace ℂ (Fin n))‖ = 1 := eA.orthonormal.1 i
    simpa only [hNorm, one_pow, mul_one] using hBound
  have hUpperB (j : V) : quadForm B (eB j : EuclideanSpace ℂ (Fin n)) ≤ sortedSpectrum hB j.val := by
    have hBound := quadForm_le_on_spectralSubspace hB (hFlagB j)
      (fun b hb ↦ sortedSpectrum_antitone hB (Finset.mem_Ici.mp hb))
    have hNorm : ‖(eB j : EuclideanSpace ℂ (Fin n))‖ = 1 := eB.orthonormal.1 j
    simpa only [hNorm, one_pow, mul_one] using hBound
  have hLowerC (k : L) : sortedSpectrum (hA.add hB) k.val ≤
      quadForm (A + B) (eC k : EuclideanSpace ℂ (Fin n)) := by
    have hBound := le_quadForm_on_spectralSubspace (hA.add hB) (hFlagC k)
      (fun c hc ↦ sortedSpectrum_antitone (hA.add hB) (Finset.mem_Iic.mp hc))
    have hNorm : ‖(eC k : EuclideanSpace ℂ (Fin n))‖ = 1 := eC.orthonormal.1 k
    simpa only [hNorm, one_pow, mul_one] using hBound
  simpa only [Finset.sum_coe_sort] using
    sum_le_sum_add_of_rayleigh_bounds A B eA eB eC
      (fun i ↦ sortedSpectrum hA i.val) (fun j ↦ sortedSpectrum hB j.val)
      (fun k ↦ sortedSpectrum (hA.add hB) k.val) hUpperA hUpperB hLowerC

/-- If the (i)-th subspace has dimension at least (i+1), we can
choose orthonormal vectors successively inside those subspaces. -/
theorem exists_orthonormal_family_mem_subspaces {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}
    (F : Fin r → Submodule ℂ E) (hF : ∀ i : Fin r, (i : ℕ) + 1 ≤ Module.finrank ℂ (F i)) :
    ∃ v : Fin r → E, Orthonormal ℂ v ∧ ∀ i, v i ∈ F i := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩, fun i ↦ i.elim0⟩
  | succ r ih =>
    obtain ⟨v, hv, hvF⟩ := ih (fun i ↦ F i.castSucc)
      (fun i ↦ by simpa only [Fin.val_castSucc] using hF i.castSucc)
    let S := Submodule.span ℂ (Set.range v)
    let T := F (Fin.last r)
    have hS : Module.finrank ℂ S = r := by
      exact (finrank_span_eq_card hv.linearIndependent).trans (Fintype.card_fin r)
    have hT : r + 1 ≤ Module.finrank ℂ T := hF (Fin.last r)
    have hOrth := S.finrank_add_finrank_orthogonal
    have hSum := Submodule.finrank_sup_add_finrank_inf_eq T Sᗮ
    have hLe := Submodule.finrank_le (T ⊔ Sᗮ)
    have hPos : 0 < Module.finrank ℂ ↥(T ⊓ Sᗮ) := by omega
    obtain ⟨u, hUne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
    let z : E := (‖(u : E)‖⁻¹ : ℂ) • (u : E)
    have hZ : ‖z‖ = 1 := norm_smul_inv_norm (fun h₀ ↦ hUne (Subtype.ext h₀))
    have hzT : z ∈ T := T.smul_mem _ u.property.1
    have hzS : z ∈ Sᗮ := (Sᗮ).smul_mem _ u.property.2
    have hCross (i : Fin r) : ⟪v i, z⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hzS
    refine ⟨Fin.snoc v z, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.snoc_last] using hZ
        · simpa only [Fin.snoc_castSucc] using hv.norm_eq_one j
      · intro i j
        refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · refine Fin.lastCases ?_ (fun b ↦ ?_) j
          · exact fun hne ↦ (hne rfl).elim
          · intro _
            simpa only [Fin.snoc_last, Fin.snoc_castSucc, inner_eq_zero_symm] using hCross b
        · refine Fin.lastCases ?_ (fun b ↦ ?_) j
          · intro _
            simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hCross a
          · intro hn
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hv.inner_eq_zero (fun h ↦ hn (congrArg Fin.castSucc h))
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.snoc_last] using hzT
      · simpa only [Fin.snoc_castSucc] using hvF j

/-- When the number of prescribed subspaces equals the ambient
dimension, the corresponding orthonormal family is a basis. -/
theorem exists_orthonormalBasis_mem_subspaces {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}
    (hRank : Module.finrank ℂ E = r)
    (F : Fin r → Submodule ℂ E) (hF : ∀ i : Fin r, (i : ℕ) + 1 ≤ Module.finrank ℂ (F i)) :
    ∃ e : OrthonormalBasis (Fin r) ℂ E, ∀ i, e i ∈ F i := by
  obtain ⟨v, hv, hMem⟩ := exists_orthonormal_family_mem_subspaces F hF
  have hFull : Submodule.span ℂ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, hRank]
  exact ⟨OrthonormalBasis.mk hv hFull.ge, fun i ↦ by simpa only [OrthonormalBasis.coe_mk] using hMem i⟩

/-- The prescribed dimensions of the intersections with `W` give an
orthonormal basis of `W` with one vector in each flag step. -/
theorem orthonormalBasis_on_flag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι] {r : ℕ}
    (W : Submodule ℂ E) (hr : Module.finrank ℂ W = r) (a : Fin r ≃ ι)
    (D : ι → Submodule ℂ E)
    (hD : ∀ i : Fin r, (i : ℕ) + 1 ≤ Module.finrank ℂ ↥(W ⊓ D (a i))) :
    ∃ e : OrthonormalBasis ι ℂ W, ∀ i : ι, (e i : E) ∈ D i := by
  let F (i : Fin r) : Submodule ℂ W := (D (a i)).comap W.subtype
  have hF (i : Fin r) : (i : ℕ) + 1 ≤ Module.finrank ℂ (F i) := by
    have eqDim := (Submodule.equivSubtypeMap W (F i)).finrank_eq
    have hMap : (F i).map W.subtype = W ⊓ D (a i) := Submodule.map_comap_subtype _ _
    rw [hMap] at eqDim
    rw [eqDim]
    exact hD i
  obtain ⟨e, he⟩ := exists_orthonormalBasis_mem_subspaces (E := W) (r := r) hr F hF
  refine ⟨e.reindex a, fun i ↦ ?_⟩
  have he' : (e (a.symm i) : E) ∈ D (a (a.symm i)) := he (a.symm i)
  simpa only [OrthonormalBasis.reindex_apply, Equiv.apply_symm_apply] using he'

/-- The Horn sum inequality follows from the dimensions of the three
flag intersections. Each enumeration orders the required subspaces
from the first basis vector to the last. -/
theorem classical_sum_le_of_spectralSubspace_finrank
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (U V L : Finset (Fin n)) {W : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    {r : ℕ} (hRank : Module.finrank ℂ W = r)
    (u : Fin r ≃ U) (v : Fin r ≃ V) (l : Fin r ≃ L)
    (hFlagA : ∀ i : Fin r, (i : ℕ) + 1 ≤ Module.finrank ℂ
      ↥(W ⊓ spectralSubspace hA (Finset.Ici (u i).val)))
    (hFlagB : ∀ i : Fin r, (i : ℕ) + 1 ≤ Module.finrank ℂ
      ↥(W ⊓ spectralSubspace hB (Finset.Ici (v i).val)))
    (hFlagC : ∀ i : Fin r, (i : ℕ) + 1 ≤ Module.finrank ℂ
      ↥(W ⊓ spectralSubspace (hA.add hB) (Finset.Iic (l i).val))) :
    (∑ k ∈ L, sortedSpectrum (hA.add hB) k) ≤
      (∑ i ∈ U, sortedSpectrum hA i) + ∑ j ∈ V, sortedSpectrum hB j := by
  obtain ⟨eA, hMemA⟩ := orthonormalBasis_on_flag W hRank u
    (fun i ↦ spectralSubspace hA (Finset.Ici i.val)) hFlagA
  obtain ⟨eB, hMemB⟩ := orthonormalBasis_on_flag W hRank v
    (fun j ↦ spectralSubspace hB (Finset.Ici j.val)) hFlagB
  obtain ⟨eC, hMemC⟩ := orthonormalBasis_on_flag W hRank l
    (fun k ↦ spectralSubspace (hA.add hB) (Finset.Iic k.val)) hFlagC
  exact classical_sum_le_of_spectralSubspace_bases hA hB U V L eA eB eC hMemA hMemB hMemC

end QtSelection.LR.Horn
