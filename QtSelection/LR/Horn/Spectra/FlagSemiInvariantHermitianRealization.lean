import QtSelection.LR.Horn.Spectra.SpectralFlagSemiInvariant
import QtSelection.LR.Horn.Spectra.UnitaryFlagMomentRealization
import QtSelection.LR.Horn.Spectra.AffineConstructibleClosure

/-!
# Hermitian realization directly from a flag semi-invariant

Under triangular normalization the value of a nonzero flag semi-invariant
is multiplied by the same modulus as the normalized Plücker tensor.
Compactness of the unitary frames gives a positive lower bound on the
orbit norm. The minimizing flags therefore realize the prescribed gap data.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Frame (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
private abbrev UGroup (n : ℕ) := Matrix.unitaryGroup (Fin (n + 1)) ℂ
private abbrev FramePoly (ι : Type*) (n : ℕ) := MvPolynomial (ι × Fin (n + 1) × Fin (n + 1)) ℂ

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem exists_unitary_nonzero_flagFrameEval
    (a : ι → Fin (n + 1) → ℕ) (P : FramePoly ι n) (hP : P ≠ 0) (h : FlagSemiInvariant a P) :
    ∃ D : ι → UGroup n, flagFrameEval (fun s ↦ (D s : Frame n)) P ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ (x : ι × Fin (n + 1) × Fin (n + 1) → ℂ), MvPolynomial.eval x P ≠ 0 := by
    by_contra! hZero
    exact hP (MvPolynomial.funext fun x ↦ by rw [hZero, map_zero])
  let F (s : ι) : Frame n := Matrix.of fun i j ↦ x (s, i, j)
  have hNE : flagFrameEval F P ≠ 0 := by
    have hCoords : (fun (s, i, j) ↦ F s i j) = x := funext fun ⟨s, i, j⟩ ↦ rfl
    change MvPolynomial.eval (fun (s, i, j) ↦ F s i j) P ≠ 0
    rwa [hCoords]
  choose D R hR hF using fun s ↦ exists_unitary_mul_upperTriangular (F s)
  have hEq := h.2 (fun s ↦ (D s : Frame n)) R hR
  have hFrame : F = fun s ↦ (D s : Frame n) * R s := funext hF
  rw [← hFrame] at hEq
  exact ⟨D, fun hZero ↦ hNE (by rw [hEq, hZero, mul_zero])⟩

omit [DecidableEq ι] in
private theorem norm_full_flagCharacter_eq_norm_prefixCharacter
    (a : ι → Fin (n + 1) → ℕ) (ha : ∀ s, Antitone (a s)) (R : ι → Frame n)
    (hR : ∀ s, (R s).IsUpperTriangular) (hDet : ∀ s, ‖(R s).det‖ = 1) :
    ‖∏ s, ∏ i, R s i i ^ a s i‖ =
      ‖flagPrefixCharacter (r := fun p : ι × Fin n ↦ p.2.val + 1)
        (fun p ↦ Nat.succ_le_succ p.2.isLt.le)
        (fun p ↦ flagGapCount (a p.1) p.2) (fun p ↦ R p.1)‖ := by
  rw [flagPrefixCharacter_eq_partition a ha R]
  have hProd :
      (∏ s, ∏ i, R s i i ^ a s i) =
        (∏ s, ∏ i, R s i i ^ (a s i - a s (Fin.last n))) *
          ∏ s, (R s).det ^ a s (Fin.last n) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro s _
    rw [Matrix.det_of_isUpperTriangular (hR s), ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_add, Nat.sub_add_cancel (ha s (Fin.le_last i))]
  rw [hProd, norm_mul]
  have hTail : ‖∏ s, (R s).det ^ a s (Fin.last n)‖ = 1 := by
    simp only [Complex.norm_prod, norm_pow, hDet, one_pow, Finset.prod_const_one]
  rw [hTail, mul_one]

private theorem det_norm_one_of_unitary_frame (D : UGroup n) : ‖(D : Frame n).det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary D.property)

/-- A nonzero flag semi-invariant bounds the norm away from zero along
some complete-flag tensor orbit. -/
theorem exists_origin_notin_orbit_closure_of_flagSemiInvariant
    (a : ι → Fin (n + 1) → ℕ) (ha : ∀ s, Antitone (a s)) (P : FramePoly ι n)
    (hP : P ≠ 0) (h : FlagSemiInvariant a P) :
    let r (p : ι × Fin n) := p.2.val + 1
    let N (p : ι × Fin n) := flagGapCount (a p.1) p.2
    ∃ D : ι → UGroup n, 0 ∉ closure (pluckerTensorOrbit r N (unitaryFlagTensor D N)) := by
  let r (p : ι × Fin n) := p.2.val + 1
  let N (p : ι × Fin n) := flagGapCount (a p.1) p.2
  let hPrefix (p : ι × Fin n) : r p ≤ n + 1 := Nat.succ_le_succ p.2.isLt.le
  let K := PluckerTensorIndex (Fin (n + 1)) r N
  obtain ⟨D, hD⟩ := exists_unitary_nonzero_flagFrameEval a P hP h
  refine ⟨D, ?_⟩
  let _ : CompactSpace (UGroup n) := compactSpace_unitary_frame (n + 1)
  let F (E : ι → UGroup n) := flagFrameEval (fun s ↦ (E s : Frame n)) P
  have hFCont : Continuous F := (MvPolynomial.continuous_eval P).comp <| continuous_pi fun p ↦ by
    rcases p with ⟨s, i, j⟩
    have hM : Continuous (fun E : ι → UGroup n ↦ (E s : Frame n)) :=
      continuous_subtype_val.comp (continuous_apply s)
    exact ((continuous_apply j).comp (continuous_apply i)).comp hM
  obtain ⟨E₀, _, hMax⟩ := (isCompact_univ : IsCompact (Set.univ : Set (ι → UGroup n))).exists_isMaxOn
    ⟨D, Set.mem_univ _⟩ hFCont.norm.continuousOn
  let C := ‖F E₀‖
  have hC : 0 < C := (norm_pos_iff.mpr hD).trans_le (hMax (Set.mem_univ D))
  let ε := ‖F D‖ / C
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hD) hC
  let Q (w : K → ℂ) : ℝ := ∑ x, ‖w x‖ ^ 2
  let O := pluckerTensorOrbit r N (unitaryFlagTensor D N)
  have hQ : Continuous Q := continuous_finsetSum _ fun x _ ↦ (continuous_apply x).norm.pow 2
  have hScale (u : ℂ) (E : ι → UGroup n) : Q (u • unitaryFlagTensor E N) = ‖u‖ ^ 2 := by
    change (∑ x, ‖(u • unitaryFlagTensor E N) x‖ ^ 2) = _
    simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, unitaryFlagTensor_normSq, mul_one]
  have hSub : O ⊆ {z | ε ^ 2 ≤ Q z} := by
    rintro _ ⟨G, hG, rfl⟩
    choose E R hR hFactor using fun s ↦ exists_unitary_mul_upperTriangular (G * (D s : Frame n))
    have hRdet (s : ι) : ‖(R s).det‖ = 1 := by
      have he := congrArg (fun A : Frame n ↦ ‖A.det‖) (hFactor s)
      simp only [Matrix.det_mul, hG, one_mul, norm_mul, det_norm_one_of_unitary_frame] at he
      exact he.symm
    let χ := flagPrefixCharacter hPrefix N (fun p ↦ R p.1)
    have hA : pluckerTensorMatrix r N G *ᵥ unitaryFlagTensor D N = χ • unitaryFlagTensor E N := by
      calc
        _ = flagPrefixTensor hPrefix N (fun p ↦ G * (D p.1 : Frame n)) := by
          simp only [unitaryFlagTensor, pluckerTensorMatrix_mulVec, flagPrefixTensor, flagPrefixFrame_mul_left]
          rfl
        _ = flagPrefixTensor hPrefix N (fun p ↦ (E p.1 : Frame n) * R p.1) :=
          congrArg (flagPrefixTensor hPrefix N) (funext fun p ↦ hFactor p.1)
        _ = _ := flagPrefixTensor_mul_right hPrefix N _ _ (fun p ↦ hR p.1)
    have hVal : F D = (∏ s, ∏ i, R s i i ^ a s i) * F E := by
      have hLeft := h.1 G hG (fun s ↦ (D s : Frame n))
      have hRight := h.2 (fun s ↦ (E s : Frame n)) R hR
      have hFrame : (fun s ↦ G * (D s : Frame n)) = fun s ↦ (E s : Frame n) * R s := funext hFactor
      rw [hFrame, hRight] at hLeft
      exact hLeft.symm
    have hVC : ‖F D‖ ≤ ‖χ‖ * C := by
      rw [hVal, norm_mul]
      have hChar : ‖∏ s, ∏ i, R s i i ^ a s i‖ = ‖χ‖ :=
        norm_full_flagCharacter_eq_norm_prefixCharacter a ha R hR hRdet
      rw [hChar]
      exact mul_le_mul_of_nonneg_left (hMax (Set.mem_univ E)) (norm_nonneg _)
    have hBound : ε ≤ ‖χ‖ := (div_le_iff₀ hC).mpr hVC
    change ε ^ 2 ≤ Q (pluckerTensorMatrix r N G *ᵥ unitaryFlagTensor D N)
    rw [hA, hScale]
    exact pow_le_pow_left₀ hε.le hBound 2
  intro hz
  have hLower := closure_minimal hSub (isClosed_le continuous_const hQ) hz
  change ε ^ 2 ≤ Q 0 at hLower
  simp [Q] at hLower
  exact hε.ne' hLower

/-- An actual nonzero flag semi-invariant gives a zero-sum Hermitian
realization of the ordered lists with the same gaps and zero total trace. -/
theorem exists_hermitian_zeroSum_of_flagSemiInvariant
    (v : ι → Fin (n + 1) → ℝ) (hv : ∀ s, Antitone (v s)) (hTrace : (∑ s, ∑ i, v s i) = 0)
    (a : ι → Fin (n + 1) → ℕ) (ha : ∀ s, Antitone (a s))
    (hGap : ∀ p : ι × Fin n, (flagGapCount (a p.1) p.2 : ℝ) = spectralListGap (v p.1) p.2)
    (P : FramePoly ι n) (hP : P ≠ 0) (h : FlagSemiInvariant a P) :
    ∃ M : ι → Frame n, ∃ hM : ∀ s, (M s).IsHermitian,
      (∑ s, M s) = 0 ∧ ∀ s, sortedSpectrum (hM s) = v s := by
  let r (p : ι × Fin n) := p.2.val + 1
  let N (p : ι × Fin n) := flagGapCount (a p.1) p.2
  obtain ⟨D, hD⟩ := exists_origin_notin_orbit_closure_of_flagSemiInvariant a ha P hP h
  let w := unitaryFlagTensor D N
  obtain ⟨S, hS, hPoints⟩ := exists_constructible_pluckerTensor_orbit r N w
  have hPreimage : (MvPolynomial.pointToPoint (k := ℂ) (K := ℂ)) ⁻¹' S = pluckerTensorOrbit r N w :=
    Set.ext hPoints
  have hNoZero : 0 ∉ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (pluckerTensorOrbit r N w)) := by
    rw [← hPreimage, zeroLocus_vanishingIdeal_eq_closure_of_constructible_closedPoints S hS]
    rw [hPreimage]
    exact hD
  obtain ⟨d, hd, q, hq, hNonzero, hInv⟩ :=
    exists_homogeneous_pluckerTensorInvariant_of_origin_notin_algebraicClosure r N w hNoZero
  exact exists_hermitian_zeroSum_of_unitaryFlagTensorInvariant D v hv hTrace N hGap hd q hq hNonzero hInv

end QtSelection.LR.Horn
