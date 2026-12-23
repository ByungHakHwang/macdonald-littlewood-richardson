import QtSelection.Geometry.Character.MonomialFiberOfCardActions
import QtSelection.Geometry.Punctual.OrderedMatchingSignRepresentation

/-!
# Reindexing the block-sign average at a named monomial point
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

universe u

set_option quotPrecheck false

variable {n m : ℕ} (D E : YoungDiagram)
variable (hD : D.card = n) (hE : E.card = m)

private abbrev orderedMatchingLabelType (_ : Type u) (n : ℕ) := OrderedLabel.{u} n
private abbrev orderedMatchingPermType (_ : Type u) (n m : ℕ) := OrderedMatchingPerm.{u} n m

variable (K : Type u) [Field K]

local notation "A" => orderedMatchingLabelType K D.card
local notation "B" => orderedMatchingLabelType K E.card
local notation "G" => orderedMatchingPermType K n m
local notation "d[" g "]" => (monomialLabelOfCardEquiv D hD).permCongr (Prod.fst g)
local notation "e[" g "]" => (monomialLabelOfCardEquiv E hE).permCongr (Prod.snd g)
local notation "sgn[" g "]" => (permutationSign (k := K) (MonoidHom.id (Equiv.Perm (A ⊕ B))) g : K)

/-- The finite average of the named term traces agrees with the block-sign
average in the coordinate labelling of the three Ferrers charts. -/
theorem monomialMatchingTermAverage_transport
    (f : Equiv.Perm A → Equiv.Perm B → ℕ → K) :
    (∑ p ∈ Finset.range (2 * (n + m) + 1), (-1 : K) ^ p * ∑ g : G,
      ((Fintype.card G : K)⁻¹ * orderedMatchingBlockSign K g) * f d[g] e[g] p) =
    ((((Fintype.card A).factorial : K) * ((Fintype.card B).factorial : K))⁻¹) *
      ∑ g : Equiv.Perm A, ∑ k : Equiv.Perm B,
        sgn[Equiv.Perm.sumCongr g k] *
          ∑ p ∈ Finset.range (Fintype.card ((A ⊕ B) ⊕ (A ⊕ B)) + 1), (-1 : K) ^ p * f g k p := by
  classical
  let π : G ≃ Equiv.Perm A × Equiv.Perm B := Equiv.prodCongr
    (monomialLabelOfCardEquiv D hD).permCongr (monomialLabelOfCardEquiv E hE).permCongr
  have hCard : (Fintype.card G : K) = ((Fintype.card A).factorial : K) * ((Fintype.card B).factorial : K) := by
    rw [Fintype.card_congr π, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Nat.cast_mul]
  have hLabels : Fintype.card ((A ⊕ B) ⊕ (A ⊕ B)) = 2 * (n + m) := by
    simp only [Fintype.card_sum, orderedMatchingLabelType, OrderedLabel, Fintype.card_ulift,
      Fintype.card_fin, hD, hE, two_mul]
  have hSum (p : ℕ) : ∑ g : G, ((Fintype.card G : K)⁻¹ * orderedMatchingBlockSign K g) * f d[g] e[g] p =
      ∑ v : Equiv.Perm A × Equiv.Perm B,
        ((Fintype.card G : K)⁻¹ * sgn[Equiv.Perm.sumCongr v.1 v.2]) * f v.1 v.2 p := by
    apply Fintype.sum_equiv π
    intro g
    change ((Fintype.card G : K)⁻¹ * orderedMatchingBlockSign K g) * f d[g] e[g] p =
      ((Fintype.card G : K)⁻¹ * sgn[Equiv.Perm.sumCongr d[g] e[g]]) * f d[g] e[g] p
    have hsgn : sgn[Equiv.Perm.sumCongr d[g] e[g]] = orderedMatchingBlockSign K g := by
      change ((Equiv.Perm.sign (Equiv.Perm.sumCongr d[g] e[g]) : ℤ) : K) = _
      rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr,
        Units.val_mul, Int.cast_mul]
      rfl
    rw [hsgn]
  simp_rw [hLabels, hSum, hCard]
  let trace (g : Equiv.Perm A × Equiv.Perm B) := sgn[Equiv.Perm.sumCongr g.1 g.2] *
    ∑ p ∈ Finset.range (2 * (n + m) + 1), (-1 : K) ^ p * f g.1 g.2 p
  have hProd : ∑ g, trace g = ∑ g : Equiv.Perm A, ∑ k : Equiv.Perm B, trace (g, k) :=
    Fintype.sum_prod_type trace
  have hProd' : ∑ g, trace g = ∑ g : Equiv.Perm A, ∑ k : Equiv.Perm B,
      sgn[Equiv.Perm.sumCongr g k] *
        ∑ p ∈ Finset.range (2 * (n + m) + 1), (-1 : K) ^ p * f g k p := hProd
  rw [← hProd']
  dsimp only [trace]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro p _
  ring

end QtSelection.Geometry.Character
