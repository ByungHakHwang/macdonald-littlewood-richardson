import QtSelection.LR.Horn.Spectra.ReducibleNormalForm
import QtSelection.LR.Horn.Spectra.SeparatedBlockCrossing
import QtSelection.LR.Horn.Spectra.SpectralNeighborhood
import QtSelection.LR.Horn.Spectra.TwoBlockBoundaryDegree

/-!
# Partial-trace crossings for common reducing blocks

For an actual common reducing split, opposite Schur signs give realizations
on both sides of the partial trace. For positive two-block spectra this
applies unless one of the unpadded Horn degrees is an equality.
-/

noncomputable section

open scoped Matrix Topology ComplexOrder
open Filter

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem sortedSpectrum_cast {d n : ℕ} (h : d = n)
    {A : Square n} (hA : A.IsHermitian) :
    sortedSpectrum (hA.submatrix (finCongr h)) = sortedSpectrum hA ∘ finCongr h := by
  subst n
  rfl

private theorem hermitianSpectra_cast {d n : ℕ} (h : d = n)
    (α β γ : Fin n → ℝ) :
    HermitianSpectra (α ∘ finCongr h) (β ∘ finCongr h) (γ ∘ finCongr h) ↔
      HermitianSpectra α β γ := by
  subst n
  rfl

private theorem sortedSpectrum_blockPair_of_reindex {n p q : ℕ}
    {A : Square n} {L : Square p} {R : Square q}
    (hA : A.IsHermitian) (hL : L.IsHermitian) (hR : R.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) (hd : p+q = n)
    (hBlock : Matrix.reindex e.symm e.symm A = Matrix.fromBlocks L 0 0 R) :
    sortedSpectrum ((blockPair_isHermitian hL hR).submatrix finSumFinEquiv.symm) =
      sortedSpectrum hA ∘ finCongr hd := by
  rw [← sortedSpectrum_cast hd hA]
  apply sortedSpectrum_eq_of_charpoly_eq
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv (blockPair L R)).charpoly =
    (Matrix.reindex (finCongr hd).symm (finCongr hd).symm A).charpoly
  rw [Matrix.charpoly_reindex, Matrix.charpoly_reindex, blockPair, ← hBlock, Matrix.charpoly_reindex]

private theorem map_interleavedLeftSlots {n p q : ℕ}
    (e : Fin p ⊕ Fin q ≃ Fin n) (d : Fin (p+q) ≃ Fin n) :
    (interleavedLeftSlots (e.trans d.symm)).map d.toEmbedding = selectedSpectralSlots e := by
  classical
  ext k
  rw [Finset.mem_map, mem_selectedSpectralSlots]
  simp only [interleavedLeftSlots, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, by simpa using h⟩
  · rintro ⟨i, rfl⟩
    exact ⟨d.symm (e (.inl i)), ⟨i, rfl⟩, d.apply_symm_apply _⟩

/-- Opposite Schur signs at a common reducing split move its partial trace
strictly in both directions through actual Hermitian realizations. -/
theorem HermitianCommonSplit.cross_of_opposite_schur_signs {n : ℕ} {A B : Square n}
    (D : HermitianCommonSplit A B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin D.p ⊕ Fin D.q ≃ Fin n) {α β γ : Fin n → ℝ}
    (hγ : StrictAnti γ)
    (hαSpec : sortedSpectrum hA = α) (hβSpec : sortedSpectrum hB = β)
    (hγSpec : sortedSpectrum (hA.add hB) = γ)
    (hLeft : sortedSpectrum ((D.leftA_isHermitian hA).add (D.leftB_isHermitian hB)) =
      fun i ↦ γ (e (.inl i)))
    (hRight : sortedSpectrum ((D.rightA_isHermitian hA).add (D.rightB_isHermitian hB)) =
      fun j ↦ γ (e (.inr j)))
    (hN : IsUnit (sylvesterDifference (D.leftA + D.leftB) (D.rightA + D.rightB)).det)
    (hOpp : HasOppositeSchurUnitColumns
      (sylvesterDifference D.leftA D.rightA) (sylvesterDifference D.leftB D.rightB)) :
    let K := selectedSpectralSlots e
    ∀ V ∈ 𝓝 γ,
      (∃ δ ∈ V, (∑ k ∈ K, γ k) < (∑ k ∈ K, δ k) ∧ HermitianSpectra α β δ) ∧
      (∃ δ ∈ V, (∑ k ∈ K, δ k) < (∑ k ∈ K, γ k) ∧ HermitianSpectra α β δ) := by
  let hAL := D.leftA_isHermitian hA
  let hAR := D.rightA_isHermitian hA
  let hBL := D.leftB_isHermitian hB
  let hBR := D.rightB_isHermitian hB
  let d := finCongr D.dimension
  let f : Fin D.p ⊕ Fin D.q ≃ Fin (D.p + D.q) := e.trans d.symm
  let α' := α ∘ d
  let β' := β ∘ d
  let γ' := γ ∘ d
  have hγ' : StrictAnti γ' := fun i j hij ↦ hγ (show d i < d j from hij)
  have hα' : sortedSpectrum ((blockPair_isHermitian hAL hAR).submatrix finSumFinEquiv.symm) =
      α' := by
    rw [sortedSpectrum_blockPair_of_reindex (D.frameA_isHermitian hA) hAL hAR D.index
      D.dimension (D.reindex_frameA hA), sortedSpectrum_unitary_conjugate hA D.U, hαSpec]
  have hβ' : sortedSpectrum ((blockPair_isHermitian hBL hBR).submatrix finSumFinEquiv.symm) =
      β' := by
    rw [sortedSpectrum_blockPair_of_reindex (D.frameB_isHermitian hB) hBL hBR D.index
      D.dimension (D.reindex_frameB hB), sortedSpectrum_unitary_conjugate hB D.U, hβSpec]
  have hSum : blockPair D.leftA D.rightA + blockPair D.leftB D.rightB =
      blockPair (D.leftA + D.leftB) (D.rightA + D.rightB) := by
    simp [blockPair, Matrix.fromBlocks_add]
  have hs := sortedSpectrum_blockPair_of_reindex
    ((D.frameA_isHermitian hA).add (D.frameB_isHermitian hB)) (hAL.add hBL) (hAR.add hBR)
    D.index D.dimension (D.reindex_frameSum hA hB)
  rw [D.frameSum_spectrum hA hB, hγSpec] at hs
  have hγ'' : sortedSpectrum (((blockPair_isHermitian hAL hAR).add
      (blockPair_isHermitian hBL hBR)).submatrix finSumFinEquiv.symm) = γ' :=
    (sortedSpectrum_congr (congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) hSum)
      _ _).trans hs
  have hfL : sortedSpectrum (hAL.add hBL) = fun i ↦ γ' (f (.inl i)) := by
    rw [hLeft]
    funext i
    simp [γ', f]
  have hfR : sortedSpectrum (hAR.add hBR) = fun j ↦ γ' (f (.inr j)) := by
    rw [hRight]
    funext j
    simp [γ', f]
  obtain ⟨u, v, _, _, hu, hv⟩ := hOpp
  rw [← sylvesterDifference_add] at hu hv
  let back (s : Fin (D.p + D.q) → ℝ) : Fin n → ℝ := s ∘ d.symm
  have hBack : Continuous back := continuous_pi (fun k ↦ continuous_apply (d.symm k))
  have hBackγ : back γ' = γ := by
    funext k
    simp [back, γ']
  have hBackSpec (s : Fin (D.p + D.q) → ℝ) (hspec : HermitianSpectra α' β' s) :
      HermitianSpectra α β (back s) := by
    apply (hermitianSpectra_cast D.dimension α β (back s)).mp
    have h : back s ∘ d = s := by
      funext k
      simp [back]
    rwa [h]
  have hBackSum (s : Fin (D.p + D.q) → ℝ) :
      (∑ k ∈ selectedSpectralSlots e, back s k) = ∑ k ∈ interleavedLeftSlots f, s k := by
    rw [← map_interleavedLeftSlots e d, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro k _
    simp [back]
  dsimp only
  intro V hV
  have hPreimage : back ⁻¹' V ∈ 𝓝 γ' := by
    apply hBack.continuousAt
    rwa [hBackγ]
  obtain ⟨⟨a, ha, haGt, haSpec⟩, ⟨b, hb, hbLt, hbSpec⟩⟩ :=
    hermitianSpectra_cross_block_of_schur_signs hAL hAR hBL hBR hγ' f hα' hβ'
      hγ'' hfL hfR hN u v hu hv (back ⁻¹' V) hPreimage
  have hCenter := hBackSum γ'
  rw [hBackγ] at hCenter
  rw [← hBackSum a, ← hCenter] at haGt
  rw [← hBackSum b, ← hCenter] at hbLt
  exact ⟨⟨back a, ha, haGt, hBackSpec a haSpec⟩, ⟨back b, hb, hbLt, hBackSpec b hbSpec⟩⟩

section Padded

variable {r₁ r₂ : ℕ}
variable {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}

/-- At a positive simple two-block realization, the wall contributed by a
reducing split has a Horn degree equality or is crossed on both sides. -/
theorem HermitianCommonSplit.padded_partialTrace_degree_or_cross
    {A B : Square (r₁ + r₂)} (D : HermitianCommonSplit A B)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hαSpec : sortedSpectrum hA = padSpectrum α)
    (hβSpec : sortedSpectrum hB = padSpectrum β)
    (hγSpec : sortedSpectrum (hA.add hB) = γ)
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hαpos : ∀ i, 0 < α i) (hβpos : ∀ j, 0 < β j) (hγpos : ∀ k, 0 < γ k)
    (eA : SortedSpectralInterleaving (padSpectrum α)
      (sortedSpectrum (D.leftA_isHermitian hA)) (sortedSpectrum (D.rightA_isHermitian hA)))
    (eB : SortedSpectralInterleaving (padSpectrum β)
      (sortedSpectrum (D.leftB_isHermitian hB)) (sortedSpectrum (D.rightB_isHermitian hB)))
    (eC : SortedSpectralInterleaving γ
      (sortedSpectrum ((D.leftA_isHermitian hA).add (D.leftB_isHermitian hB)))
      (sortedSpectrum ((D.rightA_isHermitian hA).add (D.rightB_isHermitian hB)))) :
    let I := unpaddedSpectralSlots eA.index (Nat.le_add_right r₁ r₂)
    let J := unpaddedSpectralSlots eB.index (Nat.le_add_left r₂ r₁)
    let K := selectedSpectralSlots eC.index
    0 < K.card ∧ K.card < r₁ + r₂ ∧ K.card = I.card + J.card ∧
      (∑ k ∈ K, γ k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j ∧
      ((pi K).card = (pi I).card + (pi J).card ∨
        (pi Kᶜ).card = (pi Iᶜ).card + (pi Jᶜ).card ∨
        ∀ V ∈ 𝓝 γ,
          (∃ δ ∈ V, (∑ k ∈ K, γ k) < (∑ k ∈ K, δ k) ∧ TwoBlockSpectra α β δ) ∧
          (∃ δ ∈ V, (∑ k ∈ K, δ k) < (∑ k ∈ K, γ k) ∧ TwoBlockSpectra α β δ)) := by
  let hAL := D.leftA_isHermitian hA
  let hAR := D.rightA_isHermitian hA
  let hBL := D.leftB_isHermitian hB
  let hBR := D.rightB_isHermitian hB
  have hRank := rank_add_eq_of_padded_split hAL hAR hBL hBR eA.index eB.index eC.index
    hαpos hβpos hγpos eA.left_eq eA.right_eq eB.left_eq eB.right_eq eC.left_eq eC.right_eq
  dsimp only
  refine ⟨by simpa only [card_selectedSpectralSlots] using D.p_pos, ?_, ?_, ?_, ?_⟩
  · rw [card_selectedSpectralSlots]
    exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right D.q_pos) D.dimension
  · rw [card_selectedSpectralSlots,
      card_unpaddedSpectralSlots_eq_rank hAL _ _ hαpos eA.left_eq,
      card_unpaddedSpectralSlots_eq_rank hBL _ _ hβpos eB.left_eq, hRank]
  · change (∑ k ∈ eC.leftSlots, γ k) = _
    rw [eC.sum_leftSlots, sum_unpaddedSpectralSlots, sum_unpaddedSpectralSlots,
      ← eA.left_eq, ← eB.left_eq,
      ← trace_re_eq_sum_sortedSpectrum, ← trace_re_eq_sum_sortedSpectrum,
      ← trace_re_eq_sum_sortedSpectrum, Matrix.trace_add, Complex.add_re]
  · by_cases hOpp : HasOppositeSchurUnitColumns
         (sylvesterDifference D.leftA D.rightA) (sylvesterDifference D.leftB D.rightB)
    · right
      right
      obtain ⟨hN, _, _⟩ := inertiaCount_schurComplement_add_eq_padded_degrees hAL hAR hBL hBR
        eA.index eB.index eC.index hα hβ hγ hαpos hβpos
        eA.left_eq eA.right_eq eB.left_eq eB.right_eq eC.left_eq eC.right_eq hRank
      rw [← sylvesterDifference_add] at hN
      intro V hV
      obtain ⟨⟨a, haV, ha, haSpec⟩, ⟨b, hbV, hb, hbSpec⟩⟩ :=
        D.cross_of_opposite_schur_signs hA hB eC.index hγ hαSpec hβSpec hγSpec
          eC.left_eq eC.right_eq hN hOpp V hV
      have hPSD {δ : Fin (r₁ + r₂) → ℝ}
          (hSpec : HermitianSpectra (padSpectrum α) (padSpectrum β) δ) :
          TwoBlockSpectra α β δ :=
        (twoBlockSpectra_iff_hermitian (fun i ↦ (hαpos i).le)
          (fun j ↦ (hβpos j).le)).mpr hSpec
      exact ⟨⟨a, haV, ha, hPSD haSpec⟩, ⟨b, hbV, hb, hPSD hbSpec⟩⟩
    · rcases horn_degree_or_compl_of_padded_split_no_opposite_schur_unit_columns hAL hAR hBL hBR
          eA.index eB.index eC.index hα hβ hγ hαpos hβpos
          eA.left_eq eA.right_eq eB.left_eq eB.right_eq eC.left_eq eC.right_eq hRank hOpp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- A positive simple two-block spectral boundary lies on an actual
degree wall or on an additive wall crossed by realizations on both sides. -/
theorem TwoBlockSpectra.exists_partialTrace_degree_or_cross_of_boundary
    (hReal : TwoBlockSpectra α β γ)
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hαpos : ∀ i, 0 < α i) (hβpos : ∀ j, 0 < β j) (hγpos : ∀ k, 0 < γ k)
    (hBoundary : ¬ ∀ᶠ δ in 𝓝[{s | TraceCondition α β s}] γ,
      Antitone δ → TwoBlockSpectra α β δ) :
    ∃ (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁ + r₂))),
      0 < K.card ∧ K.card < r₁ + r₂ ∧ K.card = I.card + J.card ∧
      (∑ k ∈ K, γ k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j ∧
      ((pi K).card = (pi I).card + (pi J).card ∨
        (pi Kᶜ).card = (pi Iᶜ).card + (pi Jᶜ).card ∨
        ∀ V ∈ 𝓝 γ,
          (∃ δ ∈ V, (∑ k ∈ K, γ k) < (∑ k ∈ K, δ k) ∧ TwoBlockSpectra α β δ) ∧
          (∃ δ ∈ V, (∑ k ∈ K, δ k) < (∑ k ∈ K, γ k) ∧ TwoBlockSpectra α β δ)) := by
  obtain ⟨A, B, hA, hB, hαSpec, hβSpec, hγSpec⟩ := hReal
  have hComm : ∃ T : tracelessHermitian (r₁ + r₂), T ≠ 0 ∧ Commute T.val A ∧ Commute T.val B := by
    by_contra! hNo
    apply hBoundary
    rw [← hγSpec]
    exact eventually_twoBlockSpectra_of_traceless_commutant hA hB hαSpec hβSpec
      (fun T hTA hTB ↦ by_contra fun hT ↦ hNo T hT hTA hTB)
  obtain ⟨T, hT, hTA, hTB⟩ := hComm
  obtain ⟨D, heA, heB, heC⟩ :=
    exists_hermitianCommonSpectralNormalForm_of_traceless_commutant hA.isHermitian hB.isHermitian
      hT hTA hTB
  rw [hαSpec] at heA
  rw [hβSpec] at heB
  rw [hγSpec] at heC
  obtain ⟨eA⟩ := heA
  obtain ⟨eB⟩ := heB
  obtain ⟨eC⟩ := heC
  exact ⟨_, _, _, D.padded_partialTrace_degree_or_cross hA.isHermitian hB.isHermitian
    hαSpec hβSpec hγSpec hα hβ hγ hαpos hβpos hγpos eA eB eC⟩

end Padded

end QtSelection.LR.Horn
