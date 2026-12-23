import QtSelection.LR.Horn.Spectra.GeometricHornIndices

/-!
# Geometric Horn indices at simple degree walls

For a simple reducing split, the degrees of the selected partitions
are its negative Sylvester inertia counts. Their equality gives
transversality and universal Schubert incidence at the exact slots.
-/

noncomputable section

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n p q : ℕ}

private theorem left_before_right_ties_of_strictAnti
    {a : Fin n → ℝ} {l : Fin p → ℝ} {r : Fin q → ℝ}
    (ha : StrictAnti a) (e : SortedSpectralInterleaving a l r) (i : Fin p) (j : Fin q)
    (h : l i = r j) : e.index (.inl i) < e.index (.inr j) := by
  have hs : a (e.index (.inl i)) = a (e.index (.inr j)) :=
    (congrFun e.left_eq i).symm.trans (h.trans (congrFun e.right_eq j))
  exact (Sum.inl_ne_inr (e.index.injective (ha.injective hs))).elim

/-- A degree equality at a genuine simple reducing split gives universal
Schubert incidence for the three sets of selected slots. -/
theorem geometricHornIndices_of_selected_degree_simple_split
    (hp : 0 < p) (hq : 0 < q) {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α β γ : Fin n → ℝ} (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (eA : SortedSpectralInterleaving α (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving β (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR)))
    (hDegree : (pi (selectedSpectralSlots eC.index)).card =
      (pi (selectedSpectralSlots eA.index)).card + (pi (selectedSpectralSlots eB.index)).card) :
    GeometricHornIndices (selectedSpectralSlots eA.index)
      (selectedSpectralSlots eB.index) (selectedSpectralSlots eC.index) := by
  obtain ⟨_,hNegA,_⟩ := inertiaCount_sylvesterDifference_of_simple_split hAL hAR eA.index
    hα eA.left_eq eA.right_eq
  obtain ⟨_,hNegB,_⟩ := inertiaCount_sylvesterDifference_of_simple_split hBL hBR eB.index
    hβ eB.left_eq eB.right_eq
  obtain ⟨_,hNegC,_⟩ := inertiaCount_sylvesterDifference_of_simple_split (hAL.add hBL) (hAR.add hBR)
    eC.index hγ eC.left_eq eC.right_eq
  have hDim : inertiaCount (-1) (sylvesterDifference_isHermitian hAL hAR) +
      inertiaCount (-1) (sylvesterDifference_isHermitian hBL hBR) =
      inertiaCount (-1) (sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR)) := by
    rw [hNegA,hNegB,hNegC,hDegree]
  exact ⟨p,q,eA.index,eB.index,eC.index,hp,hq,eA.left_mono,eB.left_mono,eC.left_mono,rfl,rfl,rfl,
    coordinateFlagIncidence_of_inertia_eq hAL hBL hAR hBR hα.antitone hβ.antitone hγ eA eB eC
      (left_before_right_ties_of_strictAnti hα eA) (left_before_right_ties_of_strictAnti hβ eB) hDim⟩

private def complementSpectralInterleaving {a : Fin n → ℝ} {l : Fin p → ℝ} {r : Fin q → ℝ}
    (e : SortedSpectralInterleaving a l r) : SortedSpectralInterleaving a r l where
  index := (Equiv.sumComm (Fin q) (Fin p)).trans e.index
  left_mono := e.right_mono
  right_mono := e.left_mono
  left_eq := e.right_eq
  right_eq := e.left_eq

private theorem selectedSpectralSlots_complementSpectralInterleaving
    {a : Fin n → ℝ} {l : Fin p → ℝ} {r : Fin q → ℝ} (e : SortedSpectralInterleaving a l r) :
    selectedSpectralSlots (complementSpectralInterleaving e).index = (selectedSpectralSlots e.index)ᶜ := by
  ext i
  rw [mem_selectedSpectralSlots,mem_compl_selectedSpectralSlots]
  rfl

/-- Complementary degree equality gives the geometric Horn indices of
the other reducing block. -/
theorem geometricHornIndices_of_compl_degree_simple_split
    (hp : 0 < p) (hq : 0 < q) {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α β γ : Fin n → ℝ} (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (eA : SortedSpectralInterleaving α (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving β (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR)))
    (hDegree : (pi (selectedSpectralSlots eC.index)ᶜ).card =
      (pi (selectedSpectralSlots eA.index)ᶜ).card + (pi (selectedSpectralSlots eB.index)ᶜ).card) :
    GeometricHornIndices (selectedSpectralSlots eA.index)ᶜ
      (selectedSpectralSlots eB.index)ᶜ (selectedSpectralSlots eC.index)ᶜ := by
  rw [← selectedSpectralSlots_complementSpectralInterleaving eA, ← selectedSpectralSlots_complementSpectralInterleaving eB,
    ← selectedSpectralSlots_complementSpectralInterleaving eC]
  apply geometricHornIndices_of_selected_degree_simple_split hq hp hAR hBR hAL hBL hα hβ hγ
    (complementSpectralInterleaving eA) (complementSpectralInterleaving eB) (complementSpectralInterleaving eC)
  simpa only [selectedSpectralSlots_complementSpectralInterleaving] using hDegree

/-- The selected slots of any reducing split satisfy the additive
partial-trace equality. -/
theorem selectedSpectralSlots_sum_eq_of_split
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α β γ : Fin n → ℝ}
    (eA : SortedSpectralInterleaving α (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving β (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR))) :
    (∑ k ∈ selectedSpectralSlots eC.index, γ k) =
      (∑ i ∈ selectedSpectralSlots eA.index, α i) + ∑ j ∈ selectedSpectralSlots eB.index, β j := by
  change (∑ k ∈ eC.leftSlots, γ k) = (∑ i ∈ eA.leftSlots, α i) + ∑ j ∈ eB.leftSlots, β j
  rw [eC.sum_leftSlots,eA.sum_leftSlots,eB.sum_leftSlots,
    ← trace_re_eq_sum_sortedSpectrum, ← trace_re_eq_sum_sortedSpectrum,
    ← trace_re_eq_sum_sortedSpectrum, Matrix.trace_add, Complex.add_re]

/-- The complementary slots of a reducing split also satisfy the
additive partial-trace equality. -/
theorem compl_selectedSpectralSlots_sum_eq_of_split
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α β γ : Fin n → ℝ}
    (eA : SortedSpectralInterleaving α (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving β (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR))) :
    (∑ k ∈ (selectedSpectralSlots eC.index)ᶜ, γ k) =
      (∑ i ∈ (selectedSpectralSlots eA.index)ᶜ, α i) + ∑ j ∈ (selectedSpectralSlots eB.index)ᶜ, β j := by
  simpa only [selectedSpectralSlots_complementSpectralInterleaving] using
    selectedSpectralSlots_sum_eq_of_split hAR hBR hAL hBL
      (complementSpectralInterleaving eA) (complementSpectralInterleaving eB) (complementSpectralInterleaving eC)

end QtSelection.LR.Horn
