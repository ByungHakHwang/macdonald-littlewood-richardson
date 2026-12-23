import QtSelection.ContentRule.InputExchange

/-!
# The form `E` under the exchange of the two inputs

The order of the positions does not distinguish the two inputs. So the form `E` is preserved by
the bijections of the rows and of the cells of a hook that exchange the inputs. Hence the right
projections onto the row spaces and onto the spaces of readings correspond under the exchange.
-/

noncomputable section

namespace QtSelection.ContentRule

open Geometry.MonomialTangent

section Equiv

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing K]
  {pos : ι → Position} {pos' : κ → Position}

/-- The form `E` depends only on the order of the positions. -/
theorem rowForm_equiv (e : ι ≃ κ)
    (h : ∀ i j, Precedes (pos' (e i)) (pos' (e j)) ↔ Precedes (pos i) (pos j)) (v w : ι → K) :
    rowForm pos' K (LinearEquiv.funCongrLeft K K e.symm v)
      (LinearEquiv.funCongrLeft K K e.symm w) = rowForm pos K v w := by
  have hp (i j : ι) : IsPredecessor pos' (e i) (e j) ↔ IsPredecessor pos i j := by
    simp only [IsPredecessor, ← e.forall_congr_right, h]
  simp only [rowForm, Matrix.toBilin'_apply, ← e.sum_comp, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Equiv.symm_apply_apply, Matrix.of_apply, hp, e.apply_eq_iff_eq]

variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- Right projections correspond under a linear isometry. -/
theorem IsRightProjection.conj {B : LinearMap.BilinForm K V} {B' : LinearMap.BilinForm K V'}
    {X : Submodule K V} {Q : V →ₗ[K] V} (h : IsRightProjection B X Q) (e : V ≃ₗ[K] V')
    (he : ∀ v w, B' (e v) (e w) = B v w) :
    IsRightProjection B' (X.map e.toLinearMap) (e.conj Q) where
  mem w := ⟨_, h.mem (e.symm w), rfl⟩
  fixed := by
    rintro _ ⟨v, hv, rfl⟩
    simp [LinearEquiv.conj_apply, h.fixed v hv]
  adjoint := by
    rintro _ ⟨v, hv, rfl⟩ w
    obtain ⟨w, rfl⟩ := e.surjective w
    simp [LinearEquiv.conj_apply, he, h.adjoint v hv]

end Equiv

/-- The exchange of the two inputs preserves the order of the positions. -/
theorem precedes_swapRole (p q : Position) :
    Precedes (swapRole p.1, p.2) (swapRole q.1, q.2) ↔ Precedes p q := by
  obtain ⟨r, i⟩ := p
  obtain ⟨r', j⟩ := q
  cases r <;> cases r' <;> simp [swapRole, Precedes]

section Forms

variable (K : Type*) [CommRing K]

/-- The exchange of the two inputs preserves the form `E` on the row vectors. -/
theorem rowForm_swapRows (N : ℕ) (v w : Role × Fin N → K) :
    rowForm rowPosition K (LinearEquiv.funCongrLeft K K (swapRows N).symm v)
      (LinearEquiv.funCongrLeft K K (swapRows N).symm w) = rowForm rowPosition K v w :=
  rowForm_equiv (swapRows N) (fun i j ↦ precedes_swapRole (rowPosition i) (rowPosition j)) v w

/-- The exchange of the two inputs preserves the form `E` on the vectors indexed by the cells
of a hook. -/
theorem rowForm_swapCells (T : DiagramTriple) (a l : ℕ) (v w : hookCells T a l → K) :
    rowForm (cellPosition (swapInputs T)) K
      (LinearEquiv.funCongrLeft K K (swapCells T a l).symm v)
      (LinearEquiv.funCongrLeft K K (swapCells T a l).symm w) =
        rowForm (cellPosition T) K v w :=
  rowForm_equiv (swapCells T a l)
    (fun i j ↦ precedes_swapRole (cellPosition T i) (cellPosition T j)) v w

end Forms

section Projections

variable (T : DiagramTriple)

/-- The right projections onto the row spaces correspond under the exchange of the inputs. -/
theorem IsRightProjection.swapRows {N l j : ℕ}
    {Q : (Role × Fin N → ℂ) →ₗ[ℂ] (Role × Fin N → ℂ)}
    (h : IsRightProjection (rowForm rowPosition ℂ)
      (rowSpace ℂ T (graphTangentSpace T) N l j) Q) :
    IsRightProjection (rowForm rowPosition ℂ)
      (rowSpace ℂ (swapInputs T) (graphTangentSpace (swapInputs T)) N l j)
      ((LinearEquiv.funCongrLeft ℂ ℂ (ContentRule.swapRows N).symm).conj Q) := by
  rw [rowSpace_swapInputs]
  exact h.conj _ (rowForm_swapRows ℂ N)

/-- The right projections onto the spaces of readings correspond under the exchange of the
inputs. -/
theorem IsRightProjection.swapCells {a l : ℕ}
    {Q : (hookCells T a l → ℂ) →ₗ[ℂ] (hookCells T a l → ℂ)}
    (h : IsRightProjection (rowForm (cellPosition T) ℂ)
      (readingSpace ℂ T (graphTangentSpace T) a l) Q) :
    IsRightProjection (rowForm (cellPosition (swapInputs T)) ℂ)
      (readingSpace ℂ (swapInputs T) (graphTangentSpace (swapInputs T)) a l)
      ((LinearEquiv.funCongrLeft ℂ ℂ (ContentRule.swapCells T a l).symm).conj Q) := by
  rw [readingSpace_swapInputs]
  exact h.conj _ (rowForm_swapCells ℂ T a l)

end Projections

end QtSelection.ContentRule
