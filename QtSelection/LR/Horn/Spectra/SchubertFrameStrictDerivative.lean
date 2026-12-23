import QtSelection.LR.Horn.Spectra.PolynomialMapLocalInversion
import QtSelection.LR.Horn.Spectra.SchubertExactIncidenceHomeomorph

/-!
# Analytic regularity of top-degree frame polynomials

The terminal reference cell has the full Grassmannian dimension. At
top degree the exact-position frame chart is therefore equidimensional,
and its strict derivative is invertible at every generic preimage.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n r : ℕ} {ρ : Type*} [Fintype ρ]

/-- The reference position of the open coordinate Schubert cell. -/
abbrev terminalSchubertReference (n r : ℕ) : Finset (Fin n) := (spectralPrefix n (n-r))ᶜ

theorem card_terminalSchubertReference (hr : r ≤ n) : (terminalSchubertReference n r).card = r := by
  rw [Finset.card_compl, Fintype.card_fin, card_spectralPrefix (Nat.sub_le n r)]
  omega

theorem card_pi_terminalSchubertReference (hr : r ≤ n) :
    (pi (terminalSchubertReference n r)).card = r*(n-r) := by
  have h := card_pi_add_compl (terminalSchubertReference n r)
  rw [card_terminalSchubertReference hr] at h
  have hC : (terminalSchubertReference n r)ᶜ = spectralPrefix n (n-r) := compl_compl _
  rw [hC, pi_spectralPrefix (Nat.sub_le n r), show (⊥ : YoungDiagram).card = 0 from rfl, Nat.add_zero,
    card_spectralPrefix (Nat.sub_le n r)] at h
  exact h

theorem card_schubertFrameVariable_terminal_of_top_degree
    (K : ρ → Finset (Fin n)) (hK : ∀ j, (K j).card = r) (hr : r ≤ n)
    (hDeg : r*(n-r) + ∑ j, (pi (K j)).card = Fintype.card ρ * (r*(n-r))) :
    Fintype.card (SchubertFrameVariable (terminalSchubertReference n r) K) =
      Fintype.card (ρ × Fin n × Fin n) := by
  simp only [card_schubertFrameVariable, card_terminalSchubertReference hr, card_pi_terminalSchubertReference hr,
    Fintype.card_prod, Finset.card_compl, Fintype.card_fin, hK, mul_comm (n-r) r, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change r*(n-r) + ((∑ j, (pi (K j)).card) + Fintype.card ρ * (n*n-r*(n-r))) = Fintype.card ρ * (n*n)
  have hCap : r*(n-r) ≤ n*n := Nat.mul_le_mul hr (Nat.sub_le _ _)
  have hNat := Nat.add_sub_of_le hCap
  rw [← Nat.add_assoc, hDeg, ← Nat.mul_add, hNat]

/-- A certificate for invertible strict derivatives in the terminal
reference chart of an exact top-degree Schubert incidence. -/
theorem exists_principal_open_invertible_strictFDeriv_schubertFrameProjection
    (K : ρ → Finset (Fin n)) (hK : ∀ j, (K j).card = r) (hr : r ≤ n)
    (hDeg : r*(n-r) + ∑ j, (pi (K j)).card = Fintype.card ρ * (r*(n-r))) :
    let S := terminalSchubertReference n r
    ∃ f : MvPolynomial (ρ × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      ∀ z : SchubertFrameVariable S K → ℂ, schubertFrameProjection S K z = x →
        ∃ D : (SchubertFrameVariable S K → ℂ) ≃L[ℂ] (ρ × Fin n × Fin n → ℂ),
          HasStrictFDerivAt (schubertFrameProjection S K)
            (D : (SchubertFrameVariable S K → ℂ) →L[ℂ] (ρ × Fin n × Fin n → ℂ)) z := by
  obtain ⟨f, hf, hF⟩ := exists_principal_open_invertible_strictFDeriv_polynomial
    (schubertFrameParameterPolynomial (terminalSchubertReference n r) K)
    (card_schubertFrameVariable_terminal_of_top_degree K hK hr hDeg)
  exact ⟨f, hf, fun x hx z hz ↦ hF z x hx hz⟩

end QtSelection.LR.Horn
