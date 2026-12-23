import QtSelection.LR.Horn.Spectra.SchubertIntersectionNumbers

/-!
# Generic counts for several Schubert conditions

The generic finite count is independent of the ordering of the head flags.
The case of three head flags recovers the upper Horn intersection numbers
after reversing the two input frames.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p q : ℕ}
variable {ρ τ : Type*} [Fintype ρ] [Fintype τ]

private abbrev Parameters (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n → ℂ

private theorem exists_headFlagCount (K : ρ → Finset (Fin n)) (hK : ∀ j, (K j).card = p)
    (hp : p ≤ n) (hDeg : p*(n-p) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (p*(n-p))) :
    ∃ m : ℕ, ∃ (f : MvPolynomial (ρ × Fin n × Fin n) ℂ), f ≠ 0 ∧
      ∀ x : Parameters ρ n, MvPolynomial.eval x f ≠ 0 →
        (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
        Finite (HeadFlagIncidenceFiber K p x) ∧ Nat.card (HeadFlagIncidenceFiber K p x) = m := by
  obtain ⟨f, m, hf, hF⟩ := exists_principal_open_const_card_headFlagIncidence K hK hp hDeg
  exact ⟨m, f, hf, hF⟩

/-- A finite generic head flag intersection number in nonpositive
expected dimension. -/
def headFlagIntersectionNumber (K : ρ → Finset (Fin n)) (hK : ∀ j, (K j).card = p)
    (hp : p ≤ n) (hDeg : p*(n-p) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (p*(n-p))) : ℕ :=
  Classical.choose (exists_headFlagCount K hK hp hDeg)

theorem exists_card_eq_headFlagIntersectionNumber (K : ρ → Finset (Fin n))
    (hK : ∀ j, (K j).card = p) (hp : p ≤ n)
    (hDeg : p*(n-p) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (p*(n-p))) :
    ∃ (f : MvPolynomial (ρ × Fin n × Fin n) ℂ), f ≠ 0 ∧
      ∀ x : Parameters ρ n, MvPolynomial.eval x f ≠ 0 →
        (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
        Finite (HeadFlagIncidenceFiber K p x) ∧
        Nat.card (HeadFlagIncidenceFiber K p x) = headFlagIntersectionNumber K hK hp hDeg := by
  exact Classical.choose_spec (exists_headFlagCount K hK hp hDeg)

theorem headFlagIntersectionNumber_congr {K L : ρ → Finset (Fin n)} (hKL : K = L)
    (hK : ∀ j, (K j).card = p) (hL : ∀ j, (L j).card = p) (hp : p ≤ n)
    (hDeg : p*(n-p) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (p*(n-p)))
    (hDeg' : p*(n-p) + ∑ j, (pi (L j)).card ≤ Fintype.card ρ * (p*(n-p))) :
    headFlagIntersectionNumber K hK hp hDeg = headFlagIntersectionNumber L hL hp hDeg' := by
  subst L
  rfl

private def reindexFrameParameters (n : ℕ) (e : τ ≃ ρ) :
    (τ × Fin n × Fin n) ≃ (ρ × Fin n × Fin n) := e.prodCongr (Equiv.refl _)

private def headFlagIncidenceFiberEquiv_reindex (K : ρ → Finset (Fin n)) (e : τ ≃ ρ)
    (x : Parameters ρ n) : HeadFlagIncidenceFiber K p x ≃
      HeadFlagIncidenceFiber (K ∘ e) p (x ∘ reindexFrameParameters n e) := by
  apply Equiv.subtypeEquivRight
  intro W
  constructor
  · rintro ⟨hW, hJ⟩
    exact ⟨hW, fun j a ha ↦ hJ (e j) a ha⟩
  · rintro ⟨hW, hJ⟩
    refine ⟨hW, fun j a ha ↦ ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact hJ i a ha

theorem headFlagIntersectionNumber_reindex (K : ρ → Finset (Fin n)) (e : τ ≃ ρ)
    (hK : ∀ j, (K j).card = p) (hp : p ≤ n)
    (hDeg : p*(n-p) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (p*(n-p)))
    (hDeg' : p*(n-p) + ∑ j, (pi ((K ∘ e) j)).card ≤ Fintype.card τ * (p*(n-p))) :
    headFlagIntersectionNumber K hK hp hDeg =
      headFlagIntersectionNumber (K ∘ e) (fun j ↦ hK (e j)) hp hDeg' := by
  obtain ⟨f, hf, hF⟩ := exists_card_eq_headFlagIntersectionNumber K hK hp hDeg
  obtain ⟨g, hg, hG⟩ := exists_card_eq_headFlagIntersectionNumber (K ∘ e) (fun j ↦ hK (e j)) hp hDeg'
  let E := reindexFrameParameters n e
  have hRename : MvPolynomial.rename E g ≠ 0 := fun hz ↦
    hg (MvPolynomial.rename_injective E E.injective (hz.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ := (dense_eval_ne_zero (mul_ne_zero hf hRename)).nonempty
  change MvPolynomial.eval x (f * MvPolynomial.rename E g) ≠ 0 at hx
  rw [map_mul, mul_ne_zero_iff, MvPolynomial.eval_rename] at hx
  rw [← (hF x hx.1).2.2, ← (hG (x ∘ E) hx.2).2.2]
  exact Nat.card_congr (headFlagIncidenceFiberEquiv_reindex (p := p) K e x)

/-- The head flag counts recover the enumerative constants in the upper
Horn convention. -/
theorem headFlagIntersectionNumber_hornIndices (hp : p ≤ n)
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
    (hA : StrictMono fun i ↦ eA (.inl i)) (hB : StrictMono fun i ↦ eB (.inl i))
    (hC : StrictMono fun i ↦ eC (.inl i))
    (hDeg : (pi (selectedSpectralSlots eC)).card =
      (pi (selectedSpectralSlots eA)).card + (pi (selectedSpectralSlots eB)).card) :
    headFlagIntersectionNumber (hornHeadFlagIndices eA eB eC) (card_hornHeadFlagIndices eA eB eC)
      hp (hornHeadFlagIndices_degree_bound eA eB eC hDeg) = schubertIntersectionNumber hp
        (piRectangleEquiv hp ⟨_, card_selectedSpectralSlots eA⟩)
        (piRectangleEquiv hp ⟨_, card_selectedSpectralSlots eB⟩)
        (piRectangleEquiv hp ⟨_, card_selectedSpectralSlots eC⟩) := by
  obtain ⟨f, hf, hF⟩ := exists_card_eq_schubertIntersectionNumber hp eA eB eC hA hB hC hDeg
  obtain ⟨g, hg, hG⟩ := exists_card_eq_headFlagIntersectionNumber (hornHeadFlagIndices eA eB eC)
    (card_hornHeadFlagIndices eA eB eC) hp (hornHeadFlagIndices_degree_bound eA eB eC hDeg)
  let E := hornFrameRevEquiv n
  have hRename : MvPolynomial.rename E g ≠ 0 := fun hz ↦
    hg (MvPolynomial.rename_injective E E.injective (hz.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ := (dense_eval_ne_zero (mul_ne_zero hf hRename)).nonempty
  change MvPolynomial.eval x (f * MvPolynomial.rename E g) ≠ 0 at hx
  rw [map_mul, mul_ne_zero_iff, MvPolynomial.eval_rename] at hx
  rw [← (hF x hx.1).2, ← (hG (x ∘ E) hx.2).2.2]
  exact (Nat.card_congr (splitMatrixFlagPlanesEquivHead eA eB eC hA hB hC x)).symm

end QtSelection.LR.Horn
