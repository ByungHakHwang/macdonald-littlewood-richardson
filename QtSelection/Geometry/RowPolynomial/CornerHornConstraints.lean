import QtSelection.Geometry.RowPolynomial.RowHornSupport
import QtSelection.Geometry.RowPolynomial.CornerBound

/-!
# Active corner constraints from Horn row tests
-/

namespace QtSelection.Geometry.RowPolynomials

open QtSelection.LR.Horn

/-- A two-block Horn test with its three selected sets at their actual ranks. -/
structure HornRowTest (r₁ r₂ : ℕ) where
  left : Finset (Fin r₁)
  right : Finset (Fin r₂)
  output : Finset (Fin (r₁ + r₂))
  card_eq : output.card = left.card + right.card
  coefficient_pos : 0 < LR.coefficient (pi left) (pi right) (pi output)

variable {r₁ r₂ n : ℕ}

instance : Finite (HornRowTest r₁ r₂) :=
  Finite.of_injective (fun t ↦ (t.left, t.right, t.output)) (by
    rintro ⟨I, J, H, _, _⟩ ⟨I', J', H', _, _⟩ he
    cases he
    rfl)

/-- The full Horn test supplies the row sum for the trace equation. -/
def HornRowTest.full (r₁ r₂ : ℕ) : HornRowTest r₁ r₂ where
  left := Finset.univ
  right := Finset.univ
  output := Finset.univ
  card_eq := by simp
  coefficient_pos := by simp [LR.coefficient_bot_left]

/-- Pad the index sets of a Horn test to a common boundary rank. -/
def HornRowTest.boundaryConstraint (t : HornRowTest r₁ r₂) (h : r₁ + r₂ ≤ n) :
    BoundaryConstraint n :=
  .rowSum (t.left.map (Fin.castLEEmb (Nat.le_add_right r₁ r₂ |>.trans h)))
    (t.right.map (Fin.castLEEmb (Nat.le_add_left r₂ r₁ |>.trans h)))
    (t.output.map (Fin.castLEEmb h))

/-- A row sum in a padded boundary presentation comes from an actual Horn
test when the selected row numbers agree. -/
def BoundaryConstraint.IsHornConstraint (r₁ r₂ : ℕ) : BoundaryConstraint n → Prop
  | .rowSum I J H => ∃ t : HornRowTest r₁ r₂,
      I.map Fin.valEmbedding = t.left.map Fin.valEmbedding ∧
      J.map Fin.valEmbedding = t.right.map Fin.valEmbedding ∧
      H.map Fin.valEmbedding = t.output.map Fin.valEmbedding
  | _ => True

@[simp] theorem HornRowTest.boundaryConstraint_isHornConstraint
    (t : HornRowTest r₁ r₂) (h : r₁ + r₂ ≤ n) :
    (t.boundaryConstraint h).IsHornConstraint r₁ r₂ := by
  refine ⟨t, ?_, ?_, ?_⟩ <;> simp only [Finset.map_map] <;> rfl

/-- Horn divisibilities of the canonical corner charts imply the active
divisibilities of any padded presentation by the corresponding row tests. -/
theorem hasActiveRowDivisibilities_of_affineHornRowDivisibilities
    {k : Type*} [CommRing k] [IsDomain k] {ι : Type*} {T : DiagramTriple}
    {S : Submodule k (CornerTriple k T)} {A : ι → BoundaryConstraint n}
    (hA : ∀ a, (A a).IsHornConstraint (T.left.colLen 0) (T.right.colLen 0))
    (hD : ∀ v ∈ S, AffineHornRowDivisibilities (cornerChart T.left v.1)
      (cornerChart T.right v.2.1) (cornerChart T.output v.2.2)) :
    HasActiveRowDivisibilities T S A := by
  intro v hv a I J H he _
  have ht := hA a
  rw [he] at ht
  obtain ⟨t, hI, hJ, hH⟩ := ht
  rw [hI, hJ, hH]
  exact hD v hv t.left t.right t.output t.card_eq t.coefficient_pos

end QtSelection.Geometry.RowPolynomials
