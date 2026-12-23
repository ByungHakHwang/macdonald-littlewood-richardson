import QtSelection.Geometry.Polygraph.ArrangementHorizontalCoefficients
import QtSelection.Geometry.Polygraph.CommonBasisDescent
import QtSelection.Geometry.Polygraph.RankTwoArrangementIndices
import QtSelection.Geometry.Polygraph.RankTwoArrangementVanishing
import QtSelection.Geometry.Polygraph.RankTwoBasis
import Mathlib.RingTheory.Localization.Module

/-!
# Descent of the rank-two common basis from the generic sections
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (K : Type u) [Field K] {l : ℕ}

local notation "V" => VerticalRing K (Fin 2)
local notation "F" => FractionRing V
local notation "N" => (Fin l → Fin 2) → MvPolynomial (Fin 2) F
local notation "ev" => evalHorizontalSections K (Fin 2) (Fin l)

attribute [local instance] horizontalPolynomialVerticalAlgebra

local instance fieldSectionVerticalModule : Module V N := Algebra.toModule

local instance fieldSectionScalarTower : IsScalarTower V F N :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The actual canonical basis remains independent in the generic horizontal section space. -/
theorem linearIndependent_genericCanonicalBasis :
    LinearIndependent F (fun i : BasisIndex l ↦ ev (canonicalBasis K l i)) := by
  apply (LinearIndependent.iff_fractionRing V F).mp
  apply (LinearMap.linearIndependent_iff_of_injOn (ev).toLinearMap
    (evalHorizontalSections_injective K (Fin 2) (Fin l)).injOn).mpr
  exact (canonicalBasis K l).linearIndependent

theorem canonicalBasis_mem_arrangementIdeal_iff (m r k : ℕ) (i : BasisIndex l) :
    canonicalBasis K l i ∈ prefixArrangementIdeal K 2 l m r k ↔
      i ∈ arrangementSelected l m r k := by
  rw [canonicalBasis_apply, basisFamily]
  exact basisElement_mem_arrangementIdeal_iff K i.1 i.2.1 i.2.2 m r k

/-- Generic spanning by the selected members gives the same common basis before localization. -/
theorem arrangementIdeal_eq_span_canonicalBasis_of_genericSpan (m r k : ℕ)
    (hSpan : ∀ a ∈ prefixArrangementIdeal K 2 l m r k,
      ev a ∈ Submodule.span F ((fun i : BasisIndex l ↦ ev (canonicalBasis K l i)) ''
        arrangementSelected l m r k)) :
    (prefixArrangementIdeal K 2 l m r k).restrictScalars V =
      Submodule.span V (canonicalBasis K l '' arrangementSelected l m r k) := by
  refine eq_span_basisPart_of_genericSpan (algebraMap V F) (IsFractionRing.injective V F)
    (canonicalBasis K l) (ev).toRingHom.toAddMonoidHom ?_ (linearIndependent_genericCanonicalBasis K)
    _ _ ?_ hSpan
  · intro c a
    change ev (c • a) = algebraMap V F c • ev a
    rw [map_smul]
    funext f
    change c • ev a f = algebraMap V F c • ev a f
    rfl
  · intro i hi
    exact (canonicalBasis_mem_arrangementIdeal_iff K m r k i).mpr hi

end QtSelection.Geometry.Polygraph.RankTwo
