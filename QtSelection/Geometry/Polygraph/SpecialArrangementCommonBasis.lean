import QtSelection.Geometry.Polygraph.SpecialArrangementCollisionElimination
import QtSelection.Geometry.Polygraph.SpecialArrangementCutoff
import QtSelection.Geometry.Polygraph.SpecialArrangementPreimageFree

/-!
# Special-arrangement bases from a common basis of the ground polygraph

The elimination comparisons on the generic and one-collision opens
construct the monomial basis of the actual special arrangement.
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [Fintype κ] [LinearOrder ι]

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι

/-- The ground basis is compatible with the family of arranged ideals
obtained by varying the required number of zeros. -/
def hasSpecialArrangementGroundBasis {β : Type*} (ground : Module.Basis β V A)
    (original : Finset ι) (added : Finset κ) : Prop :=
  ∀ d : ℕ, ∃ s : Set β,
    (arrangementIdeal K ι κ (d + 1) original added).restrictScalars V =
      Submodule.span V (ground '' s)

private theorem specialComparisonAllPairs (original : Finset ι) (added : Finset κ) (p : ι × ι) :
    specialArrangementEliminationComparison K ι κ original added
      (Localization.Away (verticalOpenDenominator K ι (some p))) :=
  specialArrangementEliminationComparison_some K ι κ p.1 p.2 original added

/-- Lift each ground basis vector by the powers below its cutoff. -/
def specialArrangementBasisOfCommonBasis {β : Type*} (ground : Module.Basis β V A)
    (original : Finset ι) (added : Finset κ) (h : hasSpecialArrangementGroundBasis K ι κ ground original added) :
    Module.Basis (Σ i : β, Fin (specialArrangementBasisCutoff K ι κ ground original added i))
      V (SpecialArrangementRing K ι κ original added) :=
  specialArrangementBasisOfPairComparisons K ι κ original added ground
    (specialArrangementBasisCutoff K ι κ ground original added)
    (arrangementIdeal_span_basisCutoff_of_commonBasis K ι κ ground original added h)
    (specialComparisonAllPairs K ι κ original added)

@[simp]
theorem specialArrangementBasisOfCommonBasis_apply {β : Type*} (ground : Module.Basis β V A)
    (original : Finset ι) (added : Finset κ) (h : hasSpecialArrangementGroundBasis K ι κ ground original added)
    (j : Σ i : β, Fin (specialArrangementBasisCutoff K ι κ ground original added i)) :
    specialArrangementBasisOfCommonBasis K ι κ ground original added h j =
      Ideal.Quotient.mk (specialArrangementIdeal K ι κ original added) (Polynomial.monomial j.2.val (ground j.1)) := by
  simp only [specialArrangementBasisOfCommonBasis, specialArrangementBasisOfPairComparisons,
    specialArrangementBasisOfVerticalComparisons_apply]

/-- The monomial basis is compatible with every extended ground ideal
spanned by a subset of the common ground basis. -/
theorem specialArrangementBasisOfCommonBasis_span_extendedArrangement {β : Type*}
    (ground : Module.Basis β V A)
    (original : Finset ι) (added : Finset κ) (h : hasSpecialArrangementGroundBasis K ι κ ground original added)
    (m : ℕ) (original₀ : Finset ι) (added₀ : Finset κ) (s : Set β)
    (hs : (arrangementIdeal K ι κ m original₀ added₀).restrictScalars V = Submodule.span V (ground '' s)) :
    let S := SpecialArrangementRing K ι κ original added
    ((arrangementIdeal K ι κ m original₀ added₀).map (algebraMap A S)).restrictScalars V =
      Submodule.span V ((specialArrangementBasisOfCommonBasis K ι κ ground original added h) '' {j | j.1 ∈ s}) :=
  specialArrangementBasisOfPairComparisons_span_extendedArrangement K ι κ original added ground
    (specialArrangementBasisCutoff K ι κ ground original added)
    (arrangementIdeal_span_basisCutoff_of_commonBasis K ι κ ground original added h)
    (specialComparisonAllPairs K ι κ original added) m original₀ added₀ s hs

/-- The extended ideal defines a free special preimage. -/
theorem specialArrangementPreimage_free_of_commonBasis {β : Type*}
    (ground : Module.Basis β V A)
    (original : Finset ι) (added : Finset κ) (h : hasSpecialArrangementGroundBasis K ι κ ground original added)
    (m : ℕ) (original₀ : Finset ι) (added₀ : Finset κ) (s : Set β)
    (hs : (arrangementIdeal K ι κ m original₀ added₀).restrictScalars V = Submodule.span V (ground '' s)) :
    let S := SpecialArrangementRing K ι κ original added
    Module.Free V (S ⧸ (arrangementIdeal K ι κ m original₀ added₀).map (algebraMap A S)) :=
  specialArrangementPreimage_free_of_pairComparisons K ι κ original added ground
    (specialArrangementBasisCutoff K ι κ ground original added)
    (arrangementIdeal_span_basisCutoff_of_commonBasis K ι κ ground original added h)
    (specialComparisonAllPairs K ι κ original added) m original₀ added₀ s hs

/-- The scheme-theoretic preimage in the special arrangement is reduced. -/
theorem specialArrangementPreimage_isReduced_of_commonBasis {β : Type*}
    (ground : Module.Basis β V A)
    (original : Finset ι) (added : Finset κ) (h : hasSpecialArrangementGroundBasis K ι κ ground original added)
    (m : ℕ) (original₀ : Finset ι) (added₀ : Finset κ) (s : Set β)
    (hs : (arrangementIdeal K ι κ m original₀ added₀).restrictScalars V = Submodule.span V (ground '' s)) :
    let S := SpecialArrangementRing K ι κ original added
    IsReduced (S ⧸ (arrangementIdeal K ι κ m original₀ added₀).map (algebraMap A S)) :=
  specialArrangementBasisOfPairComparisons_extendedQuotient_isReduced K ι κ original added ground
    (specialArrangementBasisCutoff K ι κ ground original added)
    (arrangementIdeal_span_basisCutoff_of_commonBasis K ι κ ground original added h)
    (specialComparisonAllPairs K ι κ original added) m original₀ added₀ s hs

end QtSelection.Geometry.Polygraph
