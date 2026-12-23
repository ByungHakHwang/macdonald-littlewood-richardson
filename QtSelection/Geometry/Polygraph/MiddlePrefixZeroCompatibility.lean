import QtSelection.Geometry.Polygraph.CoordinateAxes
import QtSelection.Geometry.Polygraph.RankTwoArrangementComponents

/-!
# Middle prefix cuts with an empty original prefix

The cut on the successive kernel is zero when no horizontal vanishing is
required, and the whole kernel when the required number is positive.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix prefixArrangementIdeal)

variable (K : Type*) [Field K] (n l : ℕ) (t : Fin (l + 1))

local notation "ι" => Fin (n + 1)
local notation "κ" => Fin (l + 1)
local notation "V" => VerticalRing K ι
local notation "earlier" => labelPrefix (l + 1) t.val
local notation "I" => prefixArrangementIdeal K (n + 1) (l + 1)
local notation "I₀" => arrangementIdeal K ι κ 1 ({0} : Finset ι) earlier
local notation "I₁" => arrangementIdeal K ι κ 1 ({0} : Finset ι) (insert t earlier)
local notation "J" => Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk I₀) I₁)

/-- Every basis of the successive kernel is compatible with cuts on an empty
original prefix. -/
theorem middlePrefix_basis_span_zeroOriginalPrefix {α : Type*} (B : Module.Basis α V J)
    (m k : ℕ) :
    ∃ s : Set α,
      (((I m 0 k ⊔ I₀).radical.map (Ideal.Quotient.mk I₀)).restrictScalars V).comap
        (J).subtype = Submodule.span V (B '' s) := by
  cases m with
  | zero =>
      refine ⟨∅, ?_⟩
      have hzero : I 0 0 k = ⊥ := arrangementIdeal_zero K ι κ _ _
      have hrad : (I₀).radical = I₀ := Ideal.radical_eq_iff.mpr
        (arrangementIdeal_isRadical K ι κ 1 _ _)
      rw [hzero, bot_sup_eq, hrad, Ideal.map_quotient_self,
        Submodule.restrictScalars_bot, Submodule.comap_bot, Submodule.ker_subtype,
        Set.image_empty, Submodule.span_empty]
  | succ m =>
      refine ⟨Set.univ, ?_⟩
      have htop : I (m + 1) 0 k = ⊤ :=
        arrangementIdeal_eq_top_of_card_lt K ι κ (m + 1) _ _ (by simp [labelPrefix])
      rw [htop, top_sup_eq, Ideal.radical_top, Ideal.map_top, Submodule.restrictScalars_top,
        Submodule.comap_top, Set.image_univ, B.span_eq]

end QtSelection.Geometry.Polygraph
