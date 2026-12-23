import QtSelection.Geometry.Column.TanisakiQuotient
import QtSelection.Geometry.Column.Coinvariant

/-!
# Finiteness of the Tanisaki quotient

The relations on the full set of labels include all the positive elementary
symmetric polynomials. The ordinary coinvariant algebra therefore surjects
onto the Tanisaki quotient, giving finiteness and a factorial dimension bound.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MvPolynomial

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "Labels" => OrderedLabel μ.card

@[simp]
theorem tanisakiThreshold_univ : tanisakiThreshold μ (Finset.univ : Finset (OrderedLabel.{u} μ.card)) = 0 := by
  have hsum := μ.transpose.sum_rowLens_eq_card
  rw [YoungDiagram.rowLens, YoungDiagram.card_transpose, YoungDiagram.colLen_transpose] at hsum
  rw [funext (YoungDiagram.rowLen_transpose μ)] at hsum
  have hsum' : ∑ j ∈ Finset.range (μ.rowLen 0), μ.colLen j = μ.card := by
    rwa [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range,
      Multiset.map_coe, Multiset.sum_coe]
  rw [tanisakiThreshold, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin,
    Nat.sub_self, ← Finset.range_eq_Ico, hsum', Nat.sub_self]

@[simp]
theorem tanisakiGenerator_univ (r : ℕ) :
    tanisakiGenerator K μ Finset.univ r = esymm Labels K r := by
  let e : (↥(Finset.univ : Finset Labels)) ≃ Labels :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact rename_esymm _ K r e

theorem esymm_mem_tanisakiIdeal {r : ℕ} (hr₀ : 0 < r) (hr : r ≤ μ.card) :
    MvPolynomial.esymm Labels K r ∈ tanisakiIdeal K μ := by
  rw [← tanisakiGenerator_univ K μ r]
  apply Ideal.subset_span
  exact ⟨Finset.univ, r, by simpa using hr, by simpa using hr₀, rfl⟩

/-- The usual coinvariant quotient surjects onto the Tanisaki quotient. -/
def coinvariantToTanisaki : Coinvariant K μ.card →ₐ[K] tanisakiQuotient K μ :=
  Ideal.Quotient.liftₐ (coinvariantIdeal K μ.card)
    ((Ideal.Quotient.mkₐ K (tanisakiIdeal K μ)).comp
      (MvPolynomial.rename (Equiv.ulift.symm : Fin μ.card ≃ Labels)))
    (fun p hp ↦ by
      change Ideal.Quotient.mk (tanisakiIdeal K μ)
        (MvPolynomial.rename (Equiv.ulift.symm : Fin μ.card ≃ Labels) p) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hle : coinvariantIdeal K μ.card ≤
          (tanisakiIdeal K μ).comap
            (MvPolynomial.rename (Equiv.ulift.symm : Fin μ.card ≃ Labels)).toRingHom := by
        apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change MvPolynomial.rename (Equiv.ulift.symm : Fin μ.card ≃ Labels)
          (MvPolynomial.esymm (Fin μ.card) K (i.val + 1)) ∈ tanisakiIdeal K μ
        rw [MvPolynomial.rename_esymm]
        exact esymm_mem_tanisakiIdeal K μ (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)
      exact hle hp)

theorem coinvariantToTanisaki_surjective : Function.Surjective (coinvariantToTanisaki K μ) := by
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨Ideal.Quotient.mk (coinvariantIdeal K μ.card)
    (MvPolynomial.rename (Equiv.ulift : Labels ≃ Fin μ.card) p), ?_⟩
  change Ideal.Quotient.mk (tanisakiIdeal K μ)
    (MvPolynomial.rename (Equiv.ulift.symm : Fin μ.card ≃ Labels)
      (MvPolynomial.rename (Equiv.ulift : Labels ≃ Fin μ.card) p)) = _
  rw [MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]

instance tanisakiQuotient_finite : Module.Finite K (tanisakiQuotient K μ) :=
  Module.Finite.of_surjective (coinvariantToTanisaki K μ).toLinearMap
    (coinvariantToTanisaki_surjective K μ)

theorem tanisakiQuotient_finrank_le_factorial :
    Module.finrank K (tanisakiQuotient K μ) ≤ μ.card.factorial :=
  (LinearMap.finrank_le_finrank_of_surjective (f := (coinvariantToTanisaki K μ).toLinearMap)
    (coinvariantToTanisaki_surjective K μ)).trans (coinvariant_finrank_le K μ.card)

end QtSelection.Geometry.Column
