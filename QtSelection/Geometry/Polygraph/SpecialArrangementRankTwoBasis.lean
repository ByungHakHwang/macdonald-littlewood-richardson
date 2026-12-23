import QtSelection.Geometry.Polygraph.PartialEliminationBasis
import QtSelection.Geometry.Polygraph.RankTwoCommonBasisDegrees
import QtSelection.Geometry.Polygraph.SpecialArrangementRankTwo

/-!
# The lifted basis of rank-two special arrangements

For two original labels, the global elimination equality and the canonical
common basis give the lifted basis of Haiman's equation (129) directly.
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph.RankTwo

variable (K : Type*) [Field K] (l r k : ℕ)

local notation "V" => VerticalRing K (Fin 2)
local notation "original" => labelPrefix 2 r
local notation "added" => labelPrefix l k
local notation "J" => specialArrangementIdeal K (Fin 2) (Fin l) original added

/-- The number of eligible labels outside the support of the given rank-two index. -/
def specialArrangementCutoff (i : BasisIndex l) : ℕ :=
  (labelPrefix 2 r \ usedLabels (exponentPair i.2.1 i.2.2) i.1 k).card

theorem specialArrangement_elimination_span (d : ℕ) :
    (partialEliminationIdeal J (d + 1)).restrictScalars V =
      Submodule.span V (canonicalBasis K l '' {i | specialArrangementCutoff l r k i ≤ d}) := by
  rw [specialArrangement_partialEliminationIdeal_eq_rankTwo]
  change (prefixArrangementIdeal K 2 l (d + 1) r k).restrictScalars V = _
  rw [arrangementIdeal_eq_span_canonicalBasis]
  congr 2
  ext i
  exact Nat.lt_succ_iff

/-- The rank-two special arrangement is free on the canonical basis vectors
multiplied by the powers of the new vertical coordinate below their cutoff. -/
def specialArrangementBasis :
    Module.Basis (Σ i : BasisIndex l, Fin (specialArrangementCutoff l r k i)) V
      (SpecialArrangementRing K (Fin 2) (Fin l) original added) :=
  partialEliminationBasis (canonicalBasis K l) (specialArrangementCutoff l r k) J
    (specialArrangement_elimination_span K l r k)

@[simp]
theorem specialArrangementBasis_apply (i : Σ j : BasisIndex l, Fin (specialArrangementCutoff l r k j)) :
    specialArrangementBasis K l r k i = Ideal.Quotient.mk J
      (Polynomial.monomial i.2.val (canonicalBasis K l i.1)) :=
  partialEliminationBasis_apply _ _ _ _ i

end QtSelection.Geometry.Polygraph.RankTwo
