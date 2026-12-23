import QtSelection.LR.Horn.Spectra.BlockRanks
import QtSelection.LR.Horn.Spectra.HornBoundaryDegree

/-!
# Horn degrees at a reducing split of padded spectra

Repeated zero entries contribute neither sign to the Sylvester difference.
The two strict inertia counts are the degrees for the positive slots,
together with the contributions of pairs containing one padded zero.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n g p q : ℕ}

/-- The selected spectral slots in the original input list, before padding. -/
def unpaddedSpectralSlots (e : Fin p ⊕ Fin q ≃ Fin n) (hg : g ≤ n) : Finset (Fin g) :=
  (selectedSpectralSlots e).preimage (Fin.castLEEmb hg) (Fin.castLEEmb hg).injective.injOn

@[simp] theorem mem_unpaddedSpectralSlots (e : Fin p ⊕ Fin q ≃ Fin n) (hg : g ≤ n)
    (k : Fin g) : k ∈ unpaddedSpectralSlots e hg ↔
      ∃ i : Fin p, e (.inl i) = Fin.castLEEmb hg k := by
  rw [unpaddedSpectralSlots, Finset.mem_preimage, mem_selectedSpectralSlots]

theorem unpaddedSpectralSlots_sumComm (e : Fin p ⊕ Fin q ≃ Fin n) (hg : g ≤ n) :
    unpaddedSpectralSlots ((Equiv.sumComm (Fin q) (Fin p)).trans e) hg =
      (unpaddedSpectralSlots e hg)ᶜ := by
  ext k
  rw [mem_unpaddedSpectralSlots, Finset.mem_compl, mem_unpaddedSpectralSlots]
  change (∃ j : Fin q, e (.inr j) = Fin.castLEEmb hg k) ↔
    ¬ (∃ i : Fin p, e (.inl i) = Fin.castLEEmb hg k)
  rw [← mem_selectedSpectralSlots, ← Finset.mem_compl, mem_compl_selectedSpectralSlots]

private def unpaddedLeftDomain (e : Fin p ⊕ Fin q ≃ Fin n) (g : ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ (e (.inl i)).val < g

private def unpaddedLeftEquiv (e : Fin p ⊕ Fin q ≃ Fin n) (hg : g ≤ n) :
    unpaddedLeftDomain e g ≃ unpaddedSpectralSlots e hg :=
  Equiv.ofBijective (fun i ↦
    ⟨⟨(e (.inl i.val)).val, (Finset.mem_filter.mp i.property).2⟩,
      (mem_unpaddedSpectralSlots e hg _).mpr ⟨i.val, Fin.ext rfl⟩⟩) (by
      constructor
      · intro i j h
        apply Subtype.ext
        apply Sum.inl.inj
        apply e.injective
        exact Fin.ext (congrArg (fun k : unpaddedSpectralSlots e hg ↦ k.val.val) h)
      · intro k
        obtain ⟨i, hi⟩ := (mem_unpaddedSpectralSlots e hg k.val).mp k.property
        have hi' : (e (.inl i)).val = k.val.val := congrArg Fin.val hi
        exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi' ▸ k.val.isLt⟩⟩,
          Subtype.ext (Fin.ext hi')⟩)

private def unpaddedRightDomain (e : Fin p ⊕ Fin q ≃ Fin n) (g : ℕ) : Finset (Fin q) :=
  unpaddedLeftDomain ((Equiv.sumComm (Fin q) (Fin p)).trans e) g

private def unpaddedRightEquiv (e : Fin p ⊕ Fin q ≃ Fin n) (hg : g ≤ n) :
    unpaddedRightDomain e g ≃ ↥((unpaddedSpectralSlots e hg)ᶜ : Finset (Fin g)) :=
  (unpaddedLeftEquiv ((Equiv.sumComm (Fin q) (Fin p)).trans e) hg).trans
    (Equiv.subtypeEquivRight fun i ↦ by
      show i ∈ unpaddedSpectralSlots ((Equiv.sumComm (Fin q) (Fin p)).trans e) hg ↔
        i ∈ (unpaddedSpectralSlots e hg)ᶜ
      rw [unpaddedSpectralSlots_sumComm])

private theorem card_filter_product_eq_card_subtypes {α β : Type*}
    (s : Finset α) (t : Finset β) (P : α × β → Prop) [DecidablePred P] :
    ((s ×ˢ t).filter P).card =
      ((Finset.univ : Finset (s × t)).filter fun k ↦ P (k.1.val, k.2.val)).card := by
  classical
  let e : (s × t) ↪ (α × β) := ⟨fun k ↦ (k.1.val, k.2.val),
    fun i j h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h))⟩
  have hMap : Finset.univ.map e = s ×ˢ t := by
    ext ⟨i, j⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      change (a.val, b.val) = (i, j) at h
      have ha : a.val = i := congrArg Prod.fst h
      have hb : b.val = j := congrArg Prod.snd h
      exact ⟨ha ▸ a.property, hb ▸ b.property⟩
    · rintro ⟨hi, hj⟩
      exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
  rw [← hMap, Finset.filter_map, Finset.card_map]
  rfl

private def finsetSlotsEquiv (I : Finset (Fin g)) : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin g :=
  ((I.orderIsoOfFin rfl).toEquiv.sumCongr
    ((Iᶜ.orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans
    (Equiv.sumCompl fun i ↦ i ∈ I)

private theorem selectedSpectralSlots_finsetSlotsEquiv (I : Finset (Fin g)) :
    selectedSpectralSlots (finsetSlotsEquiv I) = I := by
  let l := (I.orderIsoOfFin rfl).toEquiv
  ext i
  rw [mem_selectedSpectralSlots]
  change (∃ j : Fin I.card, (l j).val = i) ↔ i ∈ I
  exact ⟨fun ⟨j, h⟩ ↦ h ▸ (l j).property,
    fun hi ↦ ⟨l.symm ⟨i, hi⟩, congrArg Subtype.val (l.apply_symm_apply ⟨i, hi⟩)⟩⟩

private theorem card_pi_compl_eq_card_selected_pairs (I : Finset (Fin g)) :
    (pi Iᶜ).card = ((Finset.univ : Finset (I × ↥(Iᶜ : Finset (Fin g)))).filter
      fun k ↦ k.1.val < k.2.val).card := by
  let l := (I.orderIsoOfFin rfl).toEquiv
  let r := (Iᶜ.orderIsoOfFin rfl).toEquiv
  calc
    _ = (pi (selectedSpectralSlots (finsetSlotsEquiv I))ᶜ).card := by
      rw [selectedSpectralSlots_finsetSlotsEquiv]
    _ = ((Finset.univ : Finset (Fin I.card × Fin Iᶜ.card)).filter
        fun k ↦ (l k.1).val < (r k.2).val).card :=
      card_pi_compl_selectedSpectralSlots (finsetSlotsEquiv I)
    _ = _ := card_filter_equiv (l.prodCongr r) fun k ↦ k.1.val < k.2.val

/-- The degrees of the two complementary index sets add to the area of
the rectangle determined by their cardinalities. -/
theorem card_pi_add_compl (I : Finset (Fin g)) :
    (pi I).card + (pi Iᶜ).card = I.card * Iᶜ.card := by
  simpa only [selectedSpectralSlots_finsetSlotsEquiv] using
    card_pi_selected_add_compl (finsetSlotsEquiv I)

private theorem card_positive_padded_pairs
    (e : Fin p ⊕ Fin q ≃ Fin n) (hg : g ≤ n)
    {s : Fin g → ℝ} (hs : StrictAnti s) (hPos : ∀ i, 0 < s i) :
    ((Finset.univ : Finset (Fin p × Fin q)).filter
      fun k ↦ padSpectrum s (e (.inr k.2)) < padSpectrum s (e (.inl k.1))).card =
      (pi (unpaddedSpectralSlots e hg)ᶜ).card +
        (unpaddedSpectralSlots e hg).card * (q - (unpaddedSpectralSlots e hg)ᶜ.card) := by
  classical
  let L := unpaddedLeftDomain e g
  let R := unpaddedRightDomain e g
  let P (k : Fin p × Fin q) := e (.inl k.1) < e (.inr k.2)
  have hMemL (i : Fin p) : i ∈ L ↔ (e (.inl i)).val < g := by
    simp [L, unpaddedLeftDomain]
  have hMemR (j : Fin q) : j ∈ R ↔ (e (.inr j)).val < g := by
    simp [R, unpaddedRightDomain, unpaddedLeftDomain]
  have hSets : (Finset.univ.filter fun k : Fin p × Fin q ↦
      padSpectrum s (e (.inr k.2)) < padSpectrum s (e (.inl k.1))) =
      ((L ×ˢ R).filter P) ∪ (L ×ˢ Rᶜ) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
      Finset.mem_compl, hMemL, hMemR]
    by_cases hi : (e (.inl i)).val < g <;> by_cases hj : (e (.inr j)).val < g
    · have hOrder : s ⟨(e (.inr j)).val, hj⟩ < s ⟨(e (.inl i)).val, hi⟩ ↔
          e (.inl i) < e (.inr j) :=
        ⟨fun h ↦ lt_of_not_ge fun h' ↦ h.not_ge (hs.antitone h'), fun h ↦ hs h⟩
      simpa [padSpectrum, hi, hj, P] using hOrder
    · simp [padSpectrum, hi, hj, hPos]
    · simp [padSpectrum, hi, hj, (hPos ⟨_, hj⟩).le.not_gt]
    · simp [padSpectrum, hi, hj]
  have hDisj : Disjoint ((L ×ˢ R).filter P) (L ×ˢ Rᶜ) := Finset.disjoint_left.mpr (by
    intro k hk hk'
    exact (Finset.mem_compl.mp (Finset.mem_product.mp hk').2)
      (Finset.mem_product.mp (Finset.mem_filter.mp hk).1).2)
  have hCardL : L.card = (unpaddedSpectralSlots e hg).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (unpaddedLeftEquiv e hg)
  have hCardR : R.card = (unpaddedSpectralSlots e hg)ᶜ.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (unpaddedRightEquiv e hg)
  have hPairs : ((L ×ˢ R).filter P).card = (pi (unpaddedSpectralSlots e hg)ᶜ).card := by
    rw [card_filter_product_eq_card_subtypes, card_pi_compl_eq_card_selected_pairs]
    let f := (unpaddedLeftEquiv e hg).prodCongr (unpaddedRightEquiv e hg)
    rw [← card_filter_equiv f (fun k ↦ k.1.val < k.2.val)]
    rfl
  rw [hSets, Finset.card_union_of_disjoint hDisj, hPairs, Finset.card_product,
    Finset.card_compl, Fintype.card_fin, hCardL, hCardR]

/-- Positive Sylvester inertia for a split of a simple positive list padded by zeros. -/
theorem inertiaCount_pos_sylvesterDifference_of_padded_split
    {A : Square p} {B : Square q} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) (hg : g ≤ n) {s : Fin g → ℝ}
    (hs : StrictAnti s) (hPos : ∀ i, 0 < s i)
    (hLeft : sortedSpectrum hA = fun i ↦ padSpectrum s (e (.inl i)))
    (hRight : sortedSpectrum hB = fun j ↦ padSpectrum s (e (.inr j))) :
    let I := unpaddedSpectralSlots e hg
    inertiaCount 1 (sylvesterDifference_isHermitian hA hB) =
      (pi Iᶜ).card + I.card * (q - Iᶜ.card) := by
  dsimp only
  rw [inertiaCount_sylvesterDifference 1 hA hB, hLeft, hRight]
  simpa only [one_mul, sub_pos] using card_positive_padded_pairs e hg hs hPos

/-- Negative Sylvester inertia for a split of a simple positive list padded by zeros. -/
theorem inertiaCount_neg_sylvesterDifference_of_padded_split
    {A : Square p} {B : Square q} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) (hg : g ≤ n) {s : Fin g → ℝ}
    (hs : StrictAnti s) (hPos : ∀ i, 0 < s i)
    (hLeft : sortedSpectrum hA = fun i ↦ padSpectrum s (e (.inl i)))
    (hRight : sortedSpectrum hB = fun j ↦ padSpectrum s (e (.inr j))) :
    let I := unpaddedSpectralSlots e hg
    inertiaCount (-1) (sylvesterDifference_isHermitian hA hB) =
      (pi I).card + Iᶜ.card * (p - I.card) := by
  dsimp only
  rw [inertiaCount_sylvesterDifference (-1) hA hB, hLeft, hRight]
  simp only [neg_one_mul, neg_pos, sub_neg]
  let P (k : Fin q × Fin p) := padSpectrum s (e (.inl k.2)) < padSpectrum s (e (.inr k.1))
  change ((Finset.univ : Finset (Fin p × Fin q)).filter
    (fun k ↦ P ((Equiv.prodComm (Fin p) (Fin q)) k))).card = _
  rw [card_filter_equiv (Equiv.prodComm (Fin p) (Fin q)) P]
  have hCount := card_positive_padded_pairs ((Equiv.sumComm (Fin q) (Fin p)).trans e)
    hg hs hPos
  rwa [unpaddedSpectralSlots_sumComm, compl_compl] at hCount

private theorem rank_eq_card_nonzero_readings {A : Square p} (hA : A.IsHermitian) :
    A.rank = (Finset.univ.filter (fun i ↦ sortedSpectrum hA i ≠ 0)).card := by
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  change (Finset.univ.filter (fun i ↦ hA.eigenvalues i ≠ 0)).card = _
  rw [← card_filter_equiv (spectrumIndex p) (fun i ↦ hA.eigenvalues i ≠ 0),
    sortedSpectrum_eq_comp hA]
  rfl

/-- For positive unpadded entries, the number of selected slots is the rank
of the first matrix. -/
theorem card_unpaddedSpectralSlots_eq_rank
    {A : Square p} (hA : A.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) (hg : g ≤ n) {s : Fin g → ℝ}
    (hPos : ∀ i, 0 < s i)
    (hLeft : sortedSpectrum hA = fun i ↦ padSpectrum s (e (.inl i))) :
    (unpaddedSpectralSlots e hg).card = A.rank := by
  have hCard := Fintype.card_congr (unpaddedLeftEquiv e hg)
  simp only [Fintype.card_coe] at hCard
  rw [← hCard, rank_eq_card_nonzero_readings hA, hLeft, unpaddedLeftDomain]
  congr 1
  apply Finset.filter_congr
  intro i _
  by_cases hi : (e (.inl i)).val < g
  · simp [padSpectrum, hi, (hPos ⟨_, hi⟩).ne']
  · simp [padSpectrum, hi]

/-- Padding a positive list preserves the trace read from the selected slots,
including when the reducing block contains several zero eigenvalues. -/
theorem sum_unpaddedSpectralSlots (e : Fin p ⊕ Fin q ≃ Fin n) (hg : g ≤ n)
    (s : Fin g → ℝ) :
    (∑ k ∈ unpaddedSpectralSlots e hg, s k) = ∑ i, padSpectrum s (e (.inl i)) := by
  let I := unpaddedSpectralSlots e hg
  let T := unpaddedLeftDomain e g
  let f := unpaddedLeftEquiv e hg
  calc
    _ = ∑ k : I, s k.val := Finset.sum_attach I (fun k ↦ s k)
      |>.symm
    _ = ∑ i : T, s (f i).val := (f.sum_comp fun k ↦ s k.val).symm
    _ = ∑ i : T, padSpectrum s (e (.inl i.val)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : (e (.inl i.val)).val < g := (Finset.mem_filter.mp i.property).2
      rw [padSpectrum, dite_eq_left hi]
      rfl
    _ = ∑ i ∈ T, padSpectrum s (e (.inl i)) :=
      Finset.sum_attach T (fun i ↦ padSpectrum s (e (.inl i)))
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have h : ¬ (e (.inl i)).val < g := fun hlt ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [padSpectrum, dite_eq_right h]

section Degree

variable {r₁ r₂ : ℕ}
variable {AL BL : Square p} {AR BR : Square q}
variable (hAL : AL.IsHermitian) (hAR : AR.IsHermitian)
variable (hBL : BL.IsHermitian) (hBR : BR.IsHermitian)
variable (eA eB eC : Fin p ⊕ Fin q ≃ Fin (r₁ + r₂))
variable {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}

local notation "I" => unpaddedSpectralSlots eA (Nat.le_add_right r₁ r₂)
local notation "J" => unpaddedSpectralSlots eB (Nat.le_add_left r₂ r₁)
local notation "K" => selectedSpectralSlots eC
local notation "L" => sylvesterDifference AL AR
local notation "M" => sylvesterDifference BL BR
local notation "hL" => sylvesterDifference_isHermitian hAL hAR
local notation "hM" => sylvesterDifference_isHermitian hBL hBR
local notation "hQ" => isHermitian_shifted_schurComplement hL hM

/-- Full positive output forces the ranks of the restricted input matrices
to add to the size of each reducing block. -/
theorem rank_add_eq_of_padded_split
    (hαpos : ∀ i, 0 < α i) (hβpos : ∀ j, 0 < β j) (hγpos : ∀ k, 0 < γ k)
    (hALe : sortedSpectrum hAL = fun i ↦ padSpectrum α (eA (.inl i)))
    (hARe : sortedSpectrum hAR = fun j ↦ padSpectrum α (eA (.inr j)))
    (hBLe : sortedSpectrum hBL = fun i ↦ padSpectrum β (eB (.inl i)))
    (hBRe : sortedSpectrum hBR = fun j ↦ padSpectrum β (eB (.inr j)))
    (hCLe : sortedSpectrum (hAL.add hBL) = fun i ↦ γ (eC (.inl i)))
    (hCRe : sortedSpectrum (hAR.add hBR) = fun j ↦ γ (eC (.inr j))) :
    AL.rank + BL.rank = p := by
  have hDim : p + q = r₁ + r₂ := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr eC
  have hI := card_unpaddedSpectralSlots_eq_rank hAL eA (Nat.le_add_right r₁ r₂) hαpos hALe
  have hJ := card_unpaddedSpectralSlots_eq_rank hBL eB (Nat.le_add_left r₂ r₁) hβpos hBLe
  have hIc := card_unpaddedSpectralSlots_eq_rank hAR ((Equiv.sumComm (Fin q) (Fin p)).trans eA)
    (Nat.le_add_right r₁ r₂) hαpos hARe
  have hJc := card_unpaddedSpectralSlots_eq_rank hBR ((Equiv.sumComm (Fin q) (Fin p)).trans eB)
    (Nat.le_add_left r₂ r₁) hβpos hBRe
  rw [unpaddedSpectralSlots_sumComm] at hIc hJc
  have hA := Finset.card_add_card_compl I
  have hB := Finset.card_add_card_compl J
  rw [hI, hIc, Fintype.card_fin] at hA
  rw [hJ, hJc, Fintype.card_fin] at hB
  have hLRank : (AL + BL).rank = p := by
    rw [rank_eq_card_nonzero_readings (hAL.add hBL), hCLe,
      Finset.filter_true_of_mem (fun i _ ↦ (hγpos (eC (.inl i))).ne'),
      Finset.card_univ, Fintype.card_fin]
  have hRRank : (AR + BR).rank = q := by
    rw [rank_eq_card_nonzero_readings (hAR.add hBR), hCRe,
      Finset.filter_true_of_mem (fun i _ ↦ (hγpos (eC (.inr i))).ne'),
      Finset.card_univ, Fintype.card_fin]
  have hLadd := matrix_rank_add_le AL BL
  have hRadd := matrix_rank_add_le AR BR
  omega

/-- For a reducing block with complementary positive input ranks, the two
strict Schur inertia counts are the two unpadded Horn degree excesses. -/
theorem inertiaCount_schurComplement_add_eq_padded_degrees
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hαpos : ∀ i, 0 < α i) (hβpos : ∀ j, 0 < β j)
    (hALe : sortedSpectrum hAL = fun i ↦ padSpectrum α (eA (.inl i)))
    (hARe : sortedSpectrum hAR = fun j ↦ padSpectrum α (eA (.inr j)))
    (hBLe : sortedSpectrum hBL = fun i ↦ padSpectrum β (eB (.inl i)))
    (hBRe : sortedSpectrum hBR = fun j ↦ padSpectrum β (eB (.inr j)))
    (hCLe : sortedSpectrum (hAL.add hBL) = fun i ↦ γ (eC (.inl i)))
    (hCRe : sortedSpectrum (hAR.add hBR) = fun j ↦ γ (eC (.inr j)))
    (hRank : AL.rank + BL.rank = p) :
    IsUnit (L + M).det ∧
      (pi I).card + (pi J).card + inertiaCount 1 hQ = (pi K).card ∧
      (pi Iᶜ).card + (pi Jᶜ).card + inertiaCount (-1) hQ = (pi Kᶜ).card := by
  have hDim : p + q = r₁ + r₂ := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr eC
  have hI := card_unpaddedSpectralSlots_eq_rank hAL eA (Nat.le_add_right r₁ r₂) hαpos hALe
  have hJ := card_unpaddedSpectralSlots_eq_rank hBL eB (Nat.le_add_left r₂ r₁) hβpos hBLe
  have hp : (I).card + (J).card = p := by rw [hI, hJ, hRank]
  have hq : Iᶜ.card + Jᶜ.card = q := by
    have hi : (I).card ≤ r₁ := by simpa only [Fintype.card_fin] using (I).card_le_univ
    have hj : (J).card ≤ r₂ := by simpa only [Fintype.card_fin] using (J).card_le_univ
    simp only [Finset.card_compl, Fintype.card_fin]
    omega
  have hAp := inertiaCount_pos_sylvesterDifference_of_padded_split hAL hAR eA
    (Nat.le_add_right r₁ r₂) hα hαpos hALe hARe
  have hBp := inertiaCount_pos_sylvesterDifference_of_padded_split hBL hBR eB
    (Nat.le_add_left r₂ r₁) hβ hβpos hBLe hBRe
  have hAn := inertiaCount_neg_sylvesterDifference_of_padded_split hAL hAR eA
    (Nat.le_add_right r₁ r₂) hα hαpos hALe hARe
  have hBn := inertiaCount_neg_sylvesterDifference_of_padded_split hBL hBR eB
    (Nat.le_add_left r₂ r₁) hβ hβpos hBLe hBRe
  obtain ⟨hC, hCn, hCp⟩ := inertiaCount_sylvesterDifference_of_simple_split
    (hAL.add hBL) (hAR.add hBR) eC hγ hCLe hCRe
  rw [sylvesterDifference_add] at hC
  have hCn' : inertiaCount (-1) ((hL).add hM) = (pi K).card :=
    (inertiaCount_congr_matrix (-1) (sylvesterDifference_add AL BL AR BR)
      (sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR)) ((hL).add hM)).symm.trans hCn
  have hCp' : inertiaCount 1 ((hL).add hM) = (pi Kᶜ).card :=
    (inertiaCount_congr_matrix 1 (sylvesterDifference_add AL BL AR BR)
      (sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR)) ((hL).add hM)).symm.trans hCp
  have hSn := inertiaCount_schurComplement_add (-1) hL hM hC
  have hSp := inertiaCount_schurComplement_add 1 hL hM hC
  dsimp only at hAn hBn hAp hBp
  rw [hCn', hAn, hBn, show p - (I).card = (J).card by omega,
    show p - (J).card = (I).card by omega] at hSn
  rw [hCp', hAp, hBp, show q - Iᶜ.card = Jᶜ.card by omega,
    show q - Jᶜ.card = Iᶜ.card by omega] at hSp
  have hRect : (I).card * Iᶜ.card + (J).card * Jᶜ.card +
      ((I).card * Jᶜ.card + (J).card * Iᶜ.card) = p * q := by
    calc
      _ = ((I).card + (J).card) * (Iᶜ.card + Jᶜ.card) := by ring
      _ = _ := congrArg₂ (· * ·) hp hq
  have hIdeg := card_pi_add_compl I
  have hJdeg := card_pi_add_compl J
  have hKdeg := card_pi_selected_add_compl eC
  rw [mul_comm Iᶜ.card (J).card, mul_comm Jᶜ.card (I).card] at hSn
  exact ⟨hC, by omega, by omega⟩

/-- At a reducing split of positive two-block spectra, a Schur form without
opposite signs forces one of the two unpadded Horn degree identities. -/
theorem horn_degree_or_compl_of_padded_split_no_opposite_schur_unit_columns
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hαpos : ∀ i, 0 < α i) (hβpos : ∀ j, 0 < β j)
    (hALe : sortedSpectrum hAL = fun i ↦ padSpectrum α (eA (.inl i)))
    (hARe : sortedSpectrum hAR = fun j ↦ padSpectrum α (eA (.inr j)))
    (hBLe : sortedSpectrum hBL = fun i ↦ padSpectrum β (eB (.inl i)))
    (hBRe : sortedSpectrum hBR = fun j ↦ padSpectrum β (eB (.inr j)))
    (hCLe : sortedSpectrum (hAL.add hBL) = fun i ↦ γ (eC (.inl i)))
    (hCRe : sortedSpectrum (hAR.add hBR) = fun j ↦ γ (eC (.inr j)))
    (hRank : AL.rank + BL.rank = p)
    (hNo : ¬ HasOppositeSchurUnitColumns L M) :
    (pi K).card = (pi I).card + (pi J).card ∨
      (pi Kᶜ).card = (pi Iᶜ).card + (pi Jᶜ).card := by
  obtain ⟨_, hp, hn⟩ := inertiaCount_schurComplement_add_eq_padded_degrees hAL hAR hBL hBR
    eA eB eC hα hβ hγ hαpos hβpos hALe hARe hBLe hBRe hCLe hCRe hRank
  by_contra! hDegree
  obtain ⟨u, hu, huPos⟩ := exists_signed_unit_column_of_inertiaCount_pos 1 hQ (by omega)
  obtain ⟨v, hv, hvNeg⟩ := exists_signed_unit_column_of_inertiaCount_pos (-1) hQ (by omega)
  exact hNo ⟨u, v, hu, hv, by simpa only [one_mul] using huPos,
    by simpa only [neg_one_mul, neg_pos] using hvNeg⟩

end Degree

end QtSelection.LR.Horn
