import QtSelection.LR.Horn.Spectra.ConstructibleIncidenceDensity

/-!
# Generic counts from bounded constructible fibres

For a bounded finite family of fibres, finitely many constructible
threshold tests determine the cardinalities. A product of nonzero
polynomials makes all these tests constant on the same principal open.
-/

noncomputable section

open Topology

namespace QtSelection.LR.Horn

variable {τ : Type*}

private theorem nonempty_embedding_fin_iff_le_card (A : Type*) [Finite A] {m : ℕ} :
    Nonempty (Fin m ↪ A) ↔ m ≤ Nat.card A := by
  constructor
  · rintro ⟨e⟩
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective e e.injective
  · intro h
    exact ⟨(Fin.castLEEmb h).trans (Finite.equivFin A).symm.toEmbedding⟩

/-- Uniformly bounded fibres with constructible cardinal thresholds have
constant finite cardinality on a nonempty principal open. -/
theorem exists_principal_open_const_card_of_constructible_and_bounded
    (Fiber : (τ → ℂ) → Type*)
    (hBound : ∃ (f : MvPolynomial τ ℂ) (N : ℕ), f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      Finite (Fiber x) ∧ Nat.card (Fiber x) ≤ N)
    (hThreshold : ∀ m : ℕ, ∃ C : Set (PrimeSpectrum (MvPolynomial τ ℂ)), IsConstructible C ∧
      ∀ x : τ → ℂ, MvPolynomial.pointToPoint (k := ℂ) x ∈ C ↔ Nonempty (Fin m ↪ Fiber x)) :
    ∃ (f : MvPolynomial τ ℂ) (r : ℕ), f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      Finite (Fiber x) ∧ Nat.card (Fiber x) = r := by
  classical
  obtain ⟨g, N, hg, hG⟩ := hBound
  have hPoly (m : Fin (N + 1)) : ∃ f : MvPolynomial τ ℂ, f ≠ 0 ∧
      ((∀ x, MvPolynomial.eval x f ≠ 0 → Nonempty (Fin m.val ↪ Fiber x)) ∨
        (∀ x, MvPolynomial.eval x f ≠ 0 → ¬ Nonempty (Fin m.val ↪ Fiber x))) := by
    obtain ⟨C, hC, hIff⟩ := hThreshold m.val
    obtain ⟨f, hf, hCases⟩ := exists_const_nonvanishingLocus_of_isConstructible hC
    refine ⟨f, hf, ?_⟩
    rcases hCases with hYes | hNo
    · exact Or.inl fun x hx ↦ (hIff x).mp (hYes x hx)
    · exact Or.inr fun x hx h ↦ hNo x hx ((hIff x).mpr h)
  choose f hf hCase using hPoly
  let H := g * ∏ m : Fin (N + 1), f m
  have hH : H ≠ 0 := mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr (fun m _ ↦ hf m))
  have hNonzero (x : τ → ℂ) (hx : MvPolynomial.eval x H ≠ 0) :
      MvPolynomial.eval x g ≠ 0 ∧ ∀ m, MvPolynomial.eval x (f m) ≠ 0 := by
    change MvPolynomial.eval x (g * ∏ m : Fin (N + 1), f m) ≠ 0 at hx
    rw [map_mul, map_prod, mul_ne_zero_iff] at hx
    exact ⟨hx.1, fun m ↦ Finset.prod_ne_zero_iff.mp hx.2 m (Finset.mem_univ _)⟩
  obtain ⟨x₀, hx₀⟩ := (dense_eval_ne_zero hH).nonempty
  refine ⟨H, Nat.card (Fiber x₀), hH, fun x hx ↦ ?_⟩
  have hb₀ := hG x₀ (hNonzero x₀ hx₀).1
  have hb := hG x (hNonzero x hx).1
  let : Finite (Fiber x₀) := hb₀.1
  let : Finite (Fiber x) := hb.1
  have hEquiv (m : ℕ) (hm : m ≤ N) : m ≤ Nat.card (Fiber x) ↔ m ≤ Nat.card (Fiber x₀) := by
    let i : Fin (N + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    have hiX := (hNonzero x hx).2 i
    have hi₀ := (hNonzero x₀ hx₀).2 i
    rw [← nonempty_embedding_fin_iff_le_card, ← nonempty_embedding_fin_iff_le_card]
    rcases hCase i with hYes | hNo
    · exact ⟨fun _ ↦ hYes x₀ hi₀, fun _ ↦ hYes x hiX⟩
    · exact ⟨fun h ↦ (hNo x hiX h).elim, fun h ↦ (hNo x₀ hi₀ h).elim⟩
  exact ⟨hb.1, le_antisymm ((hEquiv _ hb.2).mp le_rfl) ((hEquiv _ hb₀.2).mpr le_rfl)⟩

end QtSelection.LR.Horn
