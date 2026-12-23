import QtSelection.LR.Horn.Spectra.SylvesterDifference

/-!
# Horn degree at a simple reducing split

The negative inertia of a Sylvester difference between complementary
spectral blocks counts the cells of the selected index partition.
The positive inertia counts the complementary partition. Consequently
a one-sided Schur form forces the degree identity on one of the two
sides of the split.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n p q : ℕ}

private def spectralLeftEmbedding (e : Fin p ⊕ Fin q ≃ Fin n) : Fin p ↪ Fin n :=
  ⟨fun i ↦ e (.inl i), fun _ _ h ↦ Sum.inl.inj (e.injective h)⟩

/-- The ambient spectral indices assigned to the first block. -/
def selectedSpectralSlots (e : Fin p ⊕ Fin q ≃ Fin n) : Finset (Fin n) :=
  Finset.univ.map (spectralLeftEmbedding e)

theorem mem_selectedSpectralSlots (e : Fin p ⊕ Fin q ≃ Fin n) (k : Fin n) :
    k ∈ selectedSpectralSlots e ↔ ∃ i : Fin p, e (.inl i) = k := by
  simp only [selectedSpectralSlots, Finset.mem_map, Finset.mem_univ, true_and, spectralLeftEmbedding]
  rfl

theorem mem_compl_selectedSpectralSlots (e : Fin p ⊕ Fin q ≃ Fin n) (k : Fin n) :
    k ∈ (selectedSpectralSlots e)ᶜ ↔ ∃ j : Fin q, e (.inr j) = k := by
  rw [Finset.mem_compl, mem_selectedSpectralSlots]
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := e.surjective k
    cases x with
    | inl i => exact (h ⟨i, rfl⟩).elim
    | inr j => exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩ ⟨i, he⟩
    have he' := e.injective he
    cases he'

@[simp]
theorem card_selectedSpectralSlots (e : Fin p ⊕ Fin q ≃ Fin n) :
    (selectedSpectralSlots e).card = p := by
  simp [selectedSpectralSlots]

private def selectedSlotEquiv (e : Fin p ⊕ Fin q ≃ Fin n) :
    Fin p ≃ selectedSpectralSlots e :=
  Equiv.ofBijective
    (fun i ↦ ⟨e (.inl i), (mem_selectedSpectralSlots e _).mpr ⟨i, rfl⟩⟩)
    ⟨fun i j h ↦ Sum.inl.inj (e.injective (congrArg Subtype.val h)),
      fun k ↦ by
        obtain ⟨i, hi⟩ := (mem_selectedSpectralSlots e _).mp k.property
        exact ⟨i, Subtype.ext hi⟩⟩

private def complementarySlotEquiv (e : Fin p ⊕ Fin q ≃ Fin n) :
    Fin q ≃ ↥((selectedSpectralSlots e)ᶜ : Finset (Fin n)) :=
  Equiv.ofBijective
    (fun j ↦ ⟨e (.inr j), (mem_compl_selectedSpectralSlots e _).mpr ⟨j, rfl⟩⟩)
    ⟨fun i j h ↦ Sum.inr.inj (e.injective (congrArg Subtype.val h)),
      fun k ↦ by
        obtain ⟨j, hj⟩ := (mem_compl_selectedSpectralSlots e _).mp k.property
        exact ⟨j, Subtype.ext hj⟩⟩

theorem selectedSpectralSlots_sumComm (e : Fin p ⊕ Fin q ≃ Fin n) :
    selectedSpectralSlots ((Equiv.sumComm (Fin q) (Fin p)).trans e) =
      (selectedSpectralSlots e)ᶜ := by
  ext k
  rw [mem_selectedSpectralSlots, mem_compl_selectedSpectralSlots]
  rfl

theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i ↦ P (e i))).card = (Finset.univ.filter P).card := by
  calc
    _ = ((Finset.univ.map e.toEmbedding).filter P).card := by
      rw [Finset.filter_map, Finset.card_map]
      rfl
    _ = _ := by rw [Finset.map_univ_equiv]

private theorem card_pi_eq_card_filter_position (X : Finset (Fin n)) :
    (pi X).card =
      ((Finset.univ : Finset (Fin X.card × Fin Xᶜ.card)).filter
        fun k ↦ position Xᶜ k.2 < position X k.1.rev).card := by
  let f : (Fin X.card × Fin Xᶜ.card) ↪ (ℕ × ℕ) :=
    ⟨fun k ↦ (k.1.val, k.2.val), fun _ _ h ↦
      Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  have hCells : (pi X).cells =
      ((Finset.univ : Finset (Fin X.card × Fin Xᶜ.card)).filter
        fun k ↦ position Xᶜ k.2 < position X k.1.rev).map f := by
    ext ⟨i, j⟩
    change (i, j) ∈ pi X ↔ _
    rw [mem_pi, Finset.mem_map]
    constructor
    · rintro ⟨hi, hj, ho⟩
      exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩
    · rintro ⟨⟨i', j'⟩, hm, he⟩
      change (i'.val, j'.val) = (i, j) at he
      cases he
      exact ⟨i'.isLt, j'.isLt, (Finset.mem_filter.mp hm).2⟩
  change (pi X).cells.card = _
  rw [hCells, Finset.card_map]

/-- The degree of the selected partition is the number of pairs with
the complementary index below the selected index. -/
theorem card_pi_selectedSpectralSlots (e : Fin p ⊕ Fin q ≃ Fin n) :
    (pi (selectedSpectralSlots e)).card =
      ((Finset.univ : Finset (Fin p × Fin q)).filter
        fun k ↦ e (.inr k.2) < e (.inl k.1)).card := by
  let X := selectedSpectralSlots e
  let l : Fin X.card ≃ Fin p := Fin.revPerm.trans
    ((X.orderIsoOfFin rfl).toEquiv.trans (selectedSlotEquiv e).symm)
  let r : Fin Xᶜ.card ≃ Fin q :=
    (Xᶜ.orderIsoOfFin rfl).toEquiv.trans (complementarySlotEquiv e).symm
  have hl (i : Fin X.card) : e (.inl (l i)) = position X i.rev := by
    change ((selectedSlotEquiv e) ((selectedSlotEquiv e).symm ((X.orderIsoOfFin rfl) i.rev))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hr (j : Fin Xᶜ.card) : e (.inr (r j)) = position Xᶜ j := by
    change ((complementarySlotEquiv e) ((complementarySlotEquiv e).symm ((Xᶜ.orderIsoOfFin rfl) j))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [card_pi_eq_card_filter_position]
  let P (k : Fin p × Fin q) : Prop := e (.inr k.2) < e (.inl k.1)
  let _ : DecidablePred P := fun k ↦ inferInstanceAs (Decidable (e (.inr k.2) < e (.inl k.1)))
  exact (congrArg Finset.card (Finset.filter_congr (fun k _ ↦ by
    change position Xᶜ k.2 < position X k.1.rev ↔ e (.inr (r k.2)) < e (.inl (l k.1))
    rw [hl, hr]))).trans (card_filter_equiv (l.prodCongr r) P)

/-- The degree of the complementary partition counts the pairs in the
opposite order. -/
theorem card_pi_compl_selectedSpectralSlots (e : Fin p ⊕ Fin q ≃ Fin n) :
    (pi (selectedSpectralSlots e)ᶜ).card =
      ((Finset.univ : Finset (Fin p × Fin q)).filter
        fun k ↦ e (.inl k.1) < e (.inr k.2)).card := by
  rw [← selectedSpectralSlots_sumComm e, card_pi_selectedSpectralSlots]
  let P (k : Fin p × Fin q) : Prop := e (.inl k.1) < e (.inr k.2)
  let _ : DecidablePred P := fun k ↦ inferInstanceAs (Decidable (e (.inl k.1) < e (.inr k.2)))
  exact card_filter_equiv (Equiv.prodComm (Fin q) (Fin p)) P


private theorem pair_sign_counts_complete (e : Fin p ⊕ Fin q ≃ Fin n) :
    ((Finset.univ : Finset (Fin p × Fin q)).filter
      fun k ↦ e (.inl k.1) < e (.inr k.2)).card +
    ((Finset.univ : Finset (Fin p × Fin q)).filter
      fun k ↦ e (.inr k.2) < e (.inl k.1)).card = p * q := by
  have hSwap (k : Fin p × Fin q) : (¬ e (.inl k.1) < e (.inr k.2)) ↔
      e (.inr k.2) < e (.inl k.1) := by
    rw [not_lt]
    have hNe : e (.inr k.2) ≠ e (.inl k.1) := by
      intro h
      have h' := e.injective h
      cases h'
    exact ⟨fun h ↦ lt_of_le_of_ne h hNe, le_of_lt⟩
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p × Fin q)))
    (fun k ↦ e (.inl k.1) < e (.inr k.2))
  simpa only [hSwap, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h

/-- The selected and complementary degrees fill the index rectangle. -/
theorem card_pi_selected_add_compl (e : Fin p ⊕ Fin q ≃ Fin n) :
    (pi (selectedSpectralSlots e)).card + (pi (selectedSpectralSlots e)ᶜ).card = p * q := by
  rw [card_pi_selectedSpectralSlots, card_pi_compl_selectedSpectralSlots, add_comm]
  exact pair_sign_counts_complete e

/-- For blocks with disjoint simple spectra, the Sylvester difference is
invertible and its two inertia counts are exactly the two partition degrees. -/
theorem inertiaCount_sylvesterDifference_of_simple_split
    {A : Square p} {B : Square q} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : Fin p ⊕ Fin q ≃ Fin n) {g : Fin n → ℝ} (hg : StrictAnti g)
    (hLeft : sortedSpectrum hA = fun i ↦ g (e (.inl i)))
    (hRight : sortedSpectrum hB = fun j ↦ g (e (.inr j))) :
    IsUnit (sylvesterDifference A B).det ∧
      inertiaCount (-1) (sylvesterDifference_isHermitian hA hB) =
        (pi (selectedSpectralSlots e)).card ∧
      inertiaCount 1 (sylvesterDifference_isHermitian hA hB) =
        (pi (selectedSpectralSlots e)ᶜ).card := by
  have hStrict (i j : Fin n) : g i < g j ↔ j < i :=
    ⟨fun h ↦ lt_of_not_ge fun hle ↦ h.not_ge (hg.antitone hle), fun h ↦ hg h⟩
  have hp : inertiaCount 1 (sylvesterDifference_isHermitian hA hB) =
      ((Finset.univ : Finset (Fin p × Fin q)).filter
        fun k ↦ e (.inl k.1) < e (.inr k.2)).card := by
    rw [inertiaCount_sylvesterDifference 1 hA hB, hLeft, hRight]
    simp only [one_mul, sub_pos, hStrict]
  have hn : inertiaCount (-1) (sylvesterDifference_isHermitian hA hB) =
      ((Finset.univ : Finset (Fin p × Fin q)).filter
        fun k ↦ e (.inr k.2) < e (.inl k.1)).card := by
    rw [inertiaCount_sylvesterDifference (-1) hA hB, hLeft, hRight]
    simp only [neg_one_mul, neg_pos, sub_neg, hStrict]
  have hSum : inertiaCount 1 (sylvesterDifference_isHermitian hA hB) +
      inertiaCount (-1) (sylvesterDifference_isHermitian hA hB) = p * q := by
    rw [hp, hn]
    exact pair_sign_counts_complete e
  exact ⟨isUnit_det_of_inertia_sum_eq _ hSum, hn.trans (card_pi_selectedSpectralSlots e).symm,
    hp.trans (card_pi_compl_selectedSpectralSlots e).symm⟩

section Split

variable {AL BL : Square p} {AR BR : Square q}
variable (hAL : AL.IsHermitian) (hAR : AR.IsHermitian) (hBL : BL.IsHermitian) (hBR : BR.IsHermitian)
variable (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
variable {α β γ : Fin n → ℝ}

/-- The two Schur inertia identities expressed as Horn partition degrees. -/
theorem inertiaCount_schurComplement_add_eq_degrees
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hALE : sortedSpectrum hAL = fun i ↦ α (eA (.inl i)))
    (hARE : sortedSpectrum hAR = fun j ↦ α (eA (.inr j)))
    (hBLE : sortedSpectrum hBL = fun i ↦ β (eB (.inl i)))
    (hBRE : sortedSpectrum hBR = fun j ↦ β (eB (.inr j)))
    (hCLE : sortedSpectrum (hAL.add hBL) = fun i ↦ γ (eC (.inl i)))
    (hCRE : sortedSpectrum (hAR.add hBR) = fun j ↦ γ (eC (.inr j))) :
    let L := sylvesterDifference AL AR
    let M := sylvesterDifference BL BR
    let hQ := isHermitian_shifted_schurComplement
      (sylvesterDifference_isHermitian hAL hAR) (sylvesterDifference_isHermitian hBL hBR)
    IsUnit (L + M).det ∧
      ((pi (selectedSpectralSlots eC)).card + inertiaCount (-1) hQ =
        (pi (selectedSpectralSlots eA)).card + (pi (selectedSpectralSlots eB)).card) ∧
      ((pi (selectedSpectralSlots eC)ᶜ).card + inertiaCount 1 hQ =
        (pi (selectedSpectralSlots eA)ᶜ).card + (pi (selectedSpectralSlots eB)ᶜ).card) := by
  let L := sylvesterDifference AL AR
  let M := sylvesterDifference BL BR
  let hL : L.IsHermitian := sylvesterDifference_isHermitian hAL hAR
  let hM : M.IsHermitian := sylvesterDifference_isHermitian hBL hBR
  let hN := hL.add hM
  let hQ := isHermitian_shifted_schurComplement hL hM
  have hAdd : sylvesterDifference (AL + BL) (AR + BR) = L + M :=
    sylvesterDifference_add AL BL AR BR
  let hC := sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR)
  obtain ⟨_, hLn, hLp⟩ := inertiaCount_sylvesterDifference_of_simple_split hAL hAR eA hα hALE hARE
  obtain ⟨_, hMn, hMp⟩ := inertiaCount_sylvesterDifference_of_simple_split hBL hBR eB hβ hBLE hBRE
  obtain ⟨hCu, hCn, hCp⟩ := inertiaCount_sylvesterDifference_of_simple_split (hAL.add hBL)
    (hAR.add hBR) eC hγ hCLE hCRE
  have hNu : IsUnit (L + M).det := by rwa [← hAdd]
  have hNn : inertiaCount (-1) hN = (pi (selectedSpectralSlots eC)).card :=
    (inertiaCount_congr_matrix (-1) hAdd hC hN).symm.trans hCn
  have hNp : inertiaCount 1 hN = (pi (selectedSpectralSlots eC)ᶜ).card :=
    (inertiaCount_congr_matrix 1 hAdd hC hN).symm.trans hCp
  have hn := inertiaCount_schurComplement_add (-1) hL hM hNu
  have hp := inertiaCount_schurComplement_add 1 hL hM hNu
  change inertiaCount (-1) hN + inertiaCount (-1) hQ =
    inertiaCount (-1) (sylvesterDifference_isHermitian hAL hAR) +
      inertiaCount (-1) (sylvesterDifference_isHermitian hBL hBR) at hn
  change inertiaCount 1 hN + inertiaCount 1 hQ =
    inertiaCount 1 (sylvesterDifference_isHermitian hAL hAR) +
      inertiaCount 1 (sylvesterDifference_isHermitian hBL hBR) at hp
  rw [hNn, hLn, hMn] at hn
  rw [hNp, hLp, hMp] at hp
  exact ⟨hNu, hn, hp⟩

end Split

/-- The shifted Schur form has opposite signs on two normalized columns. -/
def HasOppositeSchurUnitColumns {m : ℕ} (L M : Square m) : Prop :=
  ∃ u v : Matrix (Fin m) (Fin 1) ℂ, uᴴ * u = 1 ∧ vᴴ * v = 1 ∧
    0 < ((uᴴ * (M - M * (L + M)⁻¹ * M) * u) 0 0).re ∧
    ((vᴴ * (M - M * (L + M)⁻¹ * M) * v) 0 0).re < 0

/-- If the Schur form of a simple split has no opposite unit signs,
the selected index triple or its complement satisfies Horn's degree identity. -/
theorem horn_degree_or_compl_of_no_opposite_schur_unit_columns
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hAR : AR.IsHermitian) (hBL : BL.IsHermitian) (hBR : BR.IsHermitian)
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) {α β γ : Fin n → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hALE : sortedSpectrum hAL = fun i ↦ α (eA (.inl i)))
    (hARE : sortedSpectrum hAR = fun j ↦ α (eA (.inr j)))
    (hBLE : sortedSpectrum hBL = fun i ↦ β (eB (.inl i)))
    (hBRE : sortedSpectrum hBR = fun j ↦ β (eB (.inr j)))
    (hCLE : sortedSpectrum (hAL.add hBL) = fun i ↦ γ (eC (.inl i)))
    (hCRE : sortedSpectrum (hAR.add hBR) = fun j ↦ γ (eC (.inr j)))
    (hNo : ¬ HasOppositeSchurUnitColumns (sylvesterDifference AL AR) (sylvesterDifference BL BR)) :
    (pi (selectedSpectralSlots eC)).card =
      (pi (selectedSpectralSlots eA)).card + (pi (selectedSpectralSlots eB)).card ∨
    (pi (selectedSpectralSlots eC)ᶜ).card =
      (pi (selectedSpectralSlots eA)ᶜ).card + (pi (selectedSpectralSlots eB)ᶜ).card := by
  obtain ⟨_, hn, hp⟩ := inertiaCount_schurComplement_add_eq_degrees hAL hAR hBL hBR eA eB eC
    hα hβ hγ hALE hARE hBLE hBRE hCLE hCRE
  let hQ := isHermitian_shifted_schurComplement
    (sylvesterDifference_isHermitian hAL hAR) (sylvesterDifference_isHermitian hBL hBR)
  by_contra! hDegree
  have hN : 0 < inertiaCount (-1) hQ := by
    change _ + inertiaCount (-1) hQ = _ at hn
    omega
  have hP : 0 < inertiaCount 1 hQ := by
    change _ + inertiaCount 1 hQ = _ at hp
    omega
  obtain ⟨u, hu, huP⟩ := exists_signed_unit_column_of_inertiaCount_pos 1 hQ hP
  obtain ⟨v, hv, hvN⟩ := exists_signed_unit_column_of_inertiaCount_pos (-1) hQ hN
  exact hNo ⟨u, v, hu, hv, by simpa only [one_mul] using huP,
    by simpa only [neg_one_mul, neg_pos] using hvN⟩

end QtSelection.LR.Horn
