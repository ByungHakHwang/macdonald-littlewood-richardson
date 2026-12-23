import QtSelection.LR.Horn.Spectra.Weyl

/-!
# Ky Fan prefix bounds for Hermitian spectra

A principal diagonal trace is a weighted spectral sum. The weights are
between zero and one and their sum is the size of the chosen block.
The largest possible such weighted sum uses the top eigenvalues.
-/

noncomputable section

open Filter Set
open scoped Matrix InnerProductSpace Topology

namespace QtSelection.LR.Horn

variable {n r : ℕ}

/-- The zero-based indices of the first `r` entries of a length-`n` list. -/
def spectralPrefix (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ i.val < r

@[simp] theorem mem_spectralPrefix (i : Fin n) :
    i ∈ spectralPrefix n r ↔ i.val < r := by
  simp [spectralPrefix]

theorem card_spectralPrefix (hr : r ≤ n) : (spectralPrefix n r).card = r := by
  have h : spectralPrefix n r = (Finset.univ : Finset (Fin r)).map (Fin.castLEEmb hr) := by
    ext i
    rw [mem_spectralPrefix, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩,
      fun ⟨j, _, hj⟩ ↦ (congrArg Fin.val hj) ▸ j.isLt⟩
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- A weighted sum with weights in the unit interval and total mass `r`
is bounded above by the sum of the first `r` entries of a decreasing list. -/
theorem sum_mul_le_sum_spectralPrefix_of_weights {spectrum w : Fin n → ℝ}
    (hSpectrum : Antitone spectrum) (hr : r ≤ n)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1) (hMass : ∑ i, w i = (r : ℝ)) :
    (∑ i, w i * spectrum i) ≤ ∑ i ∈ spectralPrefix n r, spectrum i := by
  rcases lt_or_eq_of_le hr with hr' | he
  · let S := spectralPrefix n r
    let k : Fin n := ⟨r, hr'⟩
    let c := spectrum k
    have hHead : (∑ i ∈ S, w i * (spectrum i - c)) ≤ ∑ i ∈ S, (spectrum i - c) := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := (mem_spectralPrefix i).mp hi |>.le
      have hc : 0 ≤ spectrum i - c := sub_nonneg.mpr (hSpectrum hik)
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right (hw₁ i) hc)
    have hTail : (∑ i ∈ Sᶜ, w i * (spectrum i - c)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      have hki : k ≤ i := Nat.le_of_not_gt fun h ↦ Finset.mem_compl.mp hi
        ((mem_spectralPrefix i).mpr h)
      exact mul_nonpos_of_nonneg_of_nonpos (hw₀ i) (sub_nonpos.mpr (hSpectrum hki))
    have h := add_le_add hHead hTail
    rw [add_zero, Finset.sum_add_sum_compl] at h
    have hW : (∑ i, w i * c) = (r : ℝ) * c := by rw [← Finset.sum_mul, hMass]
    have hS : (∑ _i ∈ S, c) = (r : ℝ) * c := by
      simp [S, Finset.sum_const, nsmul_eq_mul, card_spectralPrefix hr]
    simp only [mul_sub, Finset.sum_sub_distrib, hW, hS] at h
    linarith only [h]
  · subst r
    have hEq : (∑ i, w i) = ∑ _i : Fin n, (1 : ℝ) := by simpa using hMass
    have hw (i : Fin n) : w i = 1 :=
      (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hw₁ j)).mp hEq i (Finset.mem_univ i)
    have hFull : spectralPrefix n n = Finset.univ := by
      ext i
      simp [i.isLt]
    simp [hFull, hw]

private theorem quadForm_basisFun_diag {A : Matrix (Fin n) (Fin n) ℂ} (i : Fin n) :
    quadForm A (EuclideanSpace.basisFun (Fin n) ℂ i) = (A i i).re := by
  rw [quadForm, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
  simp [Matrix.col_apply]

/-- Every principal diagonal trace is bounded by the corresponding
number of largest eigenvalues. -/
theorem sum_diag_re_le_sum_spectralPrefix {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (S : Finset (Fin n)) :
    (∑ i ∈ S, (A i i).re) ≤ ∑ j ∈ spectralPrefix n S.card, sortedSpectrum hA j := by
  let v := EuclideanSpace.basisFun (Fin n) ℂ
  let e := sortedEigenbasis hA
  let W (i j : Fin n) : ℝ := ‖⟪e j, v i⟫_ℂ‖ ^ 2
  let w (j : Fin n) : ℝ := ∑ i ∈ S, W i j
  have hRow (i : Fin n) : ∑ j, W i j = 1 := by
    simpa only [W, v.orthonormal.norm_eq_one i, one_pow] using e.sum_sq_norm_inner_right (v i)
  have hCol (j : Fin n) : ∑ i, W i j = 1 := by
    simpa only [W, e.orthonormal.norm_eq_one j, one_pow] using v.sum_sq_norm_inner_left (e j)
  have hw₀ (j : Fin n) : 0 ≤ w j := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hw₁ (j : Fin n) : w j ≤ 1 := by
    rw [← hCol j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  have hMass : ∑ j, w j = (S.card : ℝ) := by
    change (∑ j, ∑ i ∈ S, W i j) = _
    rw [Finset.sum_comm]
    simp [hRow]
  have hWeight : (∑ i ∈ S, (A i i).re) = ∑ j, w j * sortedSpectrum hA j := by
    calc
      _ = ∑ i ∈ S, ∑ j, sortedSpectrum hA j * W i j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← quadForm_basisFun_diag, quadForm_eq_sum_sortedSpectrum hA]
        simp only [W, e, v, OrthonormalBasis.repr_apply_apply]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        change _ = (∑ i ∈ S, W i j) * sortedSpectrum hA j
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hWeight]
  exact sum_mul_le_sum_spectralPrefix_of_weights (sortedSpectrum_antitone hA)
    (by simpa using Finset.card_le_univ S) hw₀ hw₁ hMass

/-- The sum of the top `r` eigenvalues of an actual Hermitian sum is
bounded by the sums of the top `r` eigenvalues of its inputs. -/
theorem HermitianSpectra.sum_spectralPrefix_le {α β γ : Fin n → ℝ}
    (h : HermitianSpectra α β γ) (hr : r ≤ n) :
    (∑ k ∈ spectralPrefix n r, γ k) ≤
      (∑ i ∈ spectralPrefix n r, α i) + ∑ j ∈ spectralPrefix n r, β j := by
  obtain ⟨A, B, hA, hB, rfl, rfl, rfl⟩ := h
  let hC := hA.add hB
  let U := star hC.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ _ U
  let S := (spectralPrefix n r).map (spectrumIndex n).toEmbedding
  have hS : S.card = r := by simp [S, card_spectralPrefix hr]
  have hHerm (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) : (F M).IsHermitian := by
    change star (F M) = F M
    rw [← map_star, show star M = M from hM]
  have hPoly (M : Matrix (Fin n) (Fin n) ℂ) : (F M).charpoly = M.charpoly := by
    rw [show F M = U.val * M * star U.val from Unitary.conjStarAlgAut_apply _ _,
        Matrix.charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self U, one_mul]
  have hDiag : F (A + B) = Matrix.diagonal (fun j ↦ (hC.eigenvalues j : ℂ)) :=
    hC.conjStarAlgAut_star_eigenvectorUnitary
  have hDiagSum : (∑ i ∈ S, (F (A + B) i i).re) =
      ∑ k ∈ spectralPrefix n r, sortedSpectrum hC k := by
    rw [hDiag]
    dsimp only [S]
    rw [Finset.sum_map, sortedSpectrum_eq_comp]
    simp [Function.comp_apply]
  have hFa := sum_diag_re_le_sum_spectralPrefix (hHerm A hA) S
  have hFb := sum_diag_re_le_sum_spectralPrefix (hHerm B hB) S
  rw [hS, sortedSpectrum_eq_of_charpoly_eq (hHerm A hA) hA (hPoly A)] at hFa
  rw [hS, sortedSpectrum_eq_of_charpoly_eq (hHerm B hB) hB (hPoly B)] at hFb
  change (∑ k ∈ spectralPrefix n r, sortedSpectrum hC k) ≤ _
  rw [← hDiagSum, map_add]
  simp only [Matrix.add_apply, Complex.add_re, Finset.sum_add_distrib]
  exact add_le_add hFa hFb


/-- Every proper prefix bound is strict at an output that is locally
realizable throughout the ordered trace slice with the same inputs. -/
theorem HermitianSpectra.sum_spectralPrefix_lt_of_eventually {α β γ : Fin n → ℝ}
    (h : HermitianSpectra α β γ)
    (hOpen : ∀ᶠ s in 𝓝[{s | TraceCondition α β s}] γ, Antitone s → HermitianSpectra α β s)
    (hr₀ : 0 < r) (hrn : r < n) :
    (∑ k ∈ spectralPrefix n r, γ k) <
      (∑ i ∈ spectralPrefix n r, α i) + ∑ j ∈ spectralPrefix n r, β j := by
  let S := spectralPrefix n r
  let d (i : Fin n) : ℝ := if i ∈ S then (n : ℝ) - (r : ℝ) else -(r : ℝ)
  let f (t : ℝ) := γ + t • d
  have hS : S.card = r := card_spectralPrefix hrn.le
  have hSc : Sᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hdHead : (∑ i ∈ S, d i) = (r : ℝ) * ((n : ℝ) - (r : ℝ)) := by
    calc
      _ = ∑ _i ∈ S, ((n : ℝ) - (r : ℝ)) :=
        Finset.sum_congr rfl (fun i hi ↦ ite_eq_left hi)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hS]
  have hdTail : (∑ i ∈ Sᶜ, d i) = ((n : ℝ) - (r : ℝ)) * -(r : ℝ) := by
    calc
      _ = ∑ _i ∈ Sᶜ, -(r : ℝ) :=
        Finset.sum_congr rfl (fun i hi ↦ ite_eq_right (Finset.mem_compl.mp hi))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hSc, Nat.cast_sub hrn.le]
  have hdTrace : (∑ i, d i) = 0 := by
    rw [← Finset.sum_add_sum_compl S d, hdHead, hdTail]
    ring
  have hdOrder : Antitone d := by
    intro i j hij
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [d, ite_eq_left hi, ite_eq_left hj, le_refl]
      · simp only [d, ite_eq_left hi, ite_eq_right hj]
        linarith only [Nat.cast_nonneg (α := ℝ) n]
    · have hj : j ∉ S := by
        intro hm
        exact hi ((mem_spectralPrefix i).mpr
          ((show i.val ≤ j.val from hij).trans_lt ((mem_spectralPrefix j).mp hm)))
      simp only [d, ite_eq_right hi, ite_eq_right hj, le_refl]
  have hOrder : Antitone γ := by
    obtain ⟨A, B, hA, hB, _, _, he⟩ := h
    rw [← he]
    exact sortedSpectrum_antitone _
  have hFOrder (t : ℝ) (ht : 0 ≤ t) : Antitone (f t) := by
    intro i j hij
    exact add_le_add (hOrder hij) (mul_le_mul_of_nonneg_left (hdOrder hij) ht)
  have hTrace := hermitianSpectra_trace h
  have hFTrace (t : ℝ) : TraceCondition α β (f t) := by
    unfold TraceCondition at hTrace ⊢
    change _ = (∑ i, (γ i + t * d i))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdTrace, mul_zero, add_zero]
    exact hTrace
  have hFHead (t : ℝ) : (∑ i ∈ S, f t i) =
      (∑ i ∈ S, γ i) + t * ((r : ℝ) * ((n : ℝ) - (r : ℝ))) := by
    change (∑ i ∈ S, (γ i + t * d i)) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdHead]
  have hF : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hF₀ : f 0 = γ := by simp [f]
  have hLim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝[{s | TraceCondition α β s}] γ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun t ↦ hFTrace t⟩
    rw [← hF₀]
    exact hF.continuousAt.continuousWithinAt
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hNear⟩ := (hPos.and (hLim.eventually hOpen)).exists
  have hBound := (hNear (hFOrder t ht.le)).sum_spectralPrefix_le hrn.le
  change (∑ i ∈ S, f t i) ≤ _ at hBound
  rw [hFHead] at hBound
  have hSize : 0 < (r : ℝ) * ((n : ℝ) - (r : ℝ)) :=
    mul_pos (by exact_mod_cast hr₀) (sub_pos.mpr (by exact_mod_cast hrn))
  exact (lt_add_of_pos_right _ (mul_pos ht hSize)).trans_le hBound

end QtSelection.LR.Horn
