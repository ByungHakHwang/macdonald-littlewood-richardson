import QtSelection.LR.Horn.Spectra.SylvesterDifference

/-!
# Transversality of the signed spectral tangent spaces

At a common reducing plane, the input tail flags give the negative
spectral spaces of their Sylvester differences. The output head flag gives
the positive space of their sum. Their common tangent direction vanishes,
and complementary total codimension makes the quotient map surjective.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Tangent (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The eigenvectors on which the signed eigenvalue is strictly positive. -/
def signedSpectralSubspace (ε : ℝ) {A : Square n} (hA : A.IsHermitian) : Submodule ℂ (Tangent n) :=
  spectralSubspace hA (Finset.univ.filter fun i ↦ 0 < ε * sortedSpectrum hA i)

theorem finrank_signedSpectralSubspace (ε : ℝ) {A : Square n} (hA : A.IsHermitian) :
    Module.finrank ℂ (signedSpectralSubspace ε hA) = inertiaCount ε hA := by
  classical
  rw [signedSpectralSubspace, finrank_spectralSubspace]
  simp only [sortedSpectrum_eq_comp, Function.comp_apply, inertiaCount]
  let P (i : Fin n) : Prop := 0 < ε * hA.eigenvalues i
  let e := spectrumIndex n
  change (Finset.univ.filter fun i ↦ P (e i)).card = (Finset.univ.filter P).card
  calc
    _ = ((Finset.univ.map e.toEmbedding).filter P).card := by
      rw [Finset.filter_map, Finset.card_map]
      rfl
    _ = _ := by rw [Finset.map_univ_equiv]

theorem signedSpectralSubspace_congr_matrix (ε : ℝ) {A B : Square n} (he : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    signedSpectralSubspace ε hA = signedSpectralSubspace ε hB := by
  subst B
  rfl

/-- The signed form on its strict spectral subspace is positive on every
nonzero vector. -/
theorem signed_quadForm_pos_of_mem_signedSpectralSubspace (ε : ℝ) {A : Square n}
    (hA : A.IsHermitian) {x : Tangent n} (hx : x ∈ signedSpectralSubspace ε hA) (hne : x ≠ 0) :
    0 < ε * quadForm A x := by
  classical
  let s := Finset.univ.filter fun i ↦ 0 < ε * sortedSpectrum hA i
  let e := sortedEigenbasis hA
  have hs : (↑(e.toBasis.repr x).support : Set (Fin n)) ⊆ s :=
    e.toBasis.mem_span_image.mp hx
  have hZero (i : Fin n) (hi : i ∉ s) : e.repr x i = 0 := by
    have hz : e.toBasis.repr x i = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ hi (hs hm)
    exact hz
  have hRepr : e.repr x ≠ 0 := fun h ↦ hne (e.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp
    (show (e.repr x : Fin n → ℂ) ≠ 0 from fun h ↦ hRepr (PiLp.ext fun j ↦ congrFun h j))
  have hiMem : i ∈ s := by by_contra he; exact hi (hZero i he)
  have hWeight : 0 < ε * sortedSpectrum hA i := (Finset.mem_filter.mp hiMem).2
  have hAll (j : Fin n) : 0 ≤ ε * sortedSpectrum hA j * ‖e.repr x j‖ ^ 2 := by
    by_cases hj : j ∈ s
    · exact mul_nonneg (Finset.mem_filter.mp hj).2.le (sq_nonneg _)
    · simp [hZero j hj]
  rw [quadForm_eq_sum_sortedSpectrum hA, Finset.mul_sum]
  simp_rw [← mul_assoc]
  have hTerm := mul_pos hWeight (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))
  exact hTerm.trans_le (Finset.single_le_sum (fun j _ ↦ hAll j) (Finset.mem_univ i))

/-- The diagonal tangent map to the three normal quotient spaces. -/
def schubertQuotientTangent (U V W : Submodule ℂ (Tangent n)) :
    Tangent n →ₗ[ℂ] ((Tangent n ⧸ U) × (Tangent n ⧸ V)) × (Tangent n ⧸ W) :=
  (U.mkQ.prod V.mkQ).prod W.mkQ

theorem ker_schubertQuotientTangent (U V W : Submodule ℂ (Tangent n)) :
    LinearMap.ker (schubertQuotientTangent U V W) = (U ⊓ V) ⊓ W := by
  rw [schubertQuotientTangent, LinearMap.ker_prod, LinearMap.ker_prod,
    Submodule.ker_mkQ, Submodule.ker_mkQ, Submodule.ker_mkQ]

/-- Trivial intersection and complementary total codimension give
surjectivity to the three normal quotients. -/
theorem surjective_schubertQuotientTangent_of_inf_eq_bot
    (U V W : Submodule ℂ (Tangent n)) (hInf : (U ⊓ V) ⊓ W = ⊥)
    (hDim : (n - Module.finrank ℂ U) + (n - Module.finrank ℂ V) +
      (n - Module.finrank ℂ W) = n) :
    Function.Surjective (schubertQuotientTangent U V W) := by
  let f := schubertQuotientTangent U V W
  have hKer : LinearMap.ker f = ⊥ := (ker_schubertQuotientTangent U V W).trans hInf
  have hRange := LinearMap.finrank_range_add_finrank_ker f
  rw [hKer, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hRange
  have hQuot (S : Submodule ℂ (Tangent n)) : Module.finrank ℂ (Tangent n ⧸ S) =
      n - Module.finrank ℂ S := by
    have h := S.finrank_quotient_add_finrank
    rw [finrank_euclideanSpace_fin] at h
    omega
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [hRange, Module.finrank_prod, Module.finrank_prod, hQuot, hQuot, hQuot, hDim]

end QtSelection.LR.Horn
