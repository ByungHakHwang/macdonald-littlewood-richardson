import QtSelection.LR.Horn.Spectra.PolynomialMapFiberCardinality
import QtSelection.LR.Horn.Spectra.SchubertFrameFiberEquiv

/-!
# Generic exact-position counts in polynomial frame charts

The polynomial fibre and the plane fibre are equivalent at invertible
frames. Finite families of exact-position strata then contribute the sum
of their individual generic counts.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Plane (n : ℕ) := Submodule ℂ (Fin n → ℂ)
variable {n : ℕ} {ρ : Type*} [Fintype ρ]

/-- The number of planes with fixed exact positions is constant on a
principal open restricted to tuples of invertible frames. -/
theorem exists_principal_open_const_card_schubertPositionFiber
    (S : Finset (Fin n)) (T : ρ → Finset (Fin n)) (hCard : ∀ j, (T j).card = S.card)
    (hDim : Fintype.card (SchubertFrameVariable S T) ≤ Fintype.card (ρ × Fin n × Fin n)) :
    ∃ (f : MvPolynomial (ρ × Fin n × Fin n) ℂ) (r : ℕ), f ≠ 0 ∧
      ∀ y : ρ × Fin n × Fin n → ℂ, MvPolynomial.eval y f ≠ 0 →
        (∀ j, (Matrix.of fun i k : Fin n ↦ y (j, i, k)).det ≠ 0) →
        let Y := {W : Plane n // flagPosition W (coordinateHead n) = S ∧ ∀ j,
          flagPosition (W.map (Matrix.of fun i k ↦ y (j, i, k)).mulVecLin) (coordinateHead n) = T j}
        Finite Y ∧ Nat.card Y = r := by
  obtain ⟨f, r, hf, hCount⟩ := exists_principal_open_const_card_polynomial_fibers_of_card_le
    (schubertFrameParameterPolynomial S T) hDim
  refine ⟨f, r, hf, fun y hy hDet ↦ ?_⟩
  obtain ⟨hFinite, hCardinal⟩ := hCount y hy
  let : Finite {x : SchubertFrameVariable S T → ℂ //
    (fun u ↦ MvPolynomial.eval x (schubertFrameParameterPolynomial S T u)) = y} := hFinite
  let e := schubertFramePositionFiberEquiv S T hCard y hDet
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e).symm.trans hCardinal⟩

/-- Simultaneous generic counts of finitely many fibre types give a
generic count for their disjoint union. -/
theorem exists_principal_open_const_card_sigma {τ ι : Type*} [Fintype ι]
    (Fiber : ι → (τ → ℂ) → Type*) (Good : (τ → ℂ) → Prop)
    (hEach : ∀ j : ι, ∃ (f : MvPolynomial τ ℂ) (r : ℕ), f ≠ 0 ∧
      ∀ y, MvPolynomial.eval y f ≠ 0 → Good y → Finite (Fiber j y) ∧ Nat.card (Fiber j y) = r) :
    ∃ (f : MvPolynomial τ ℂ) (r : ℕ), f ≠ 0 ∧ ∀ y, MvPolynomial.eval y f ≠ 0 → Good y →
      Finite (Σ j, Fiber j y) ∧ Nat.card (Σ j, Fiber j y) = r := by
  classical
  choose f r hf hCount using hEach
  let H := ∏ j, f j
  refine ⟨H, ∑ j, r j, Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hf j), fun y hy hGood ↦ ?_⟩
  have hy' : ∀ j, MvPolynomial.eval y (f j) ≠ 0 := by
    change MvPolynomial.eval y (∏ j, f j) ≠ 0 at hy
    rw [map_prod] at hy
    exact fun j ↦ Finset.prod_ne_zero_iff.mp hy j (Finset.mem_univ j)
  let : ∀ j, Finite (Fiber j y) := fun j ↦ (hCount j y (hy' j) hGood).1
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_sigma]
  exact Finset.sum_congr rfl (fun j _ ↦ (hCount j y (hy' j) hGood).2)

end QtSelection.LR.Horn
