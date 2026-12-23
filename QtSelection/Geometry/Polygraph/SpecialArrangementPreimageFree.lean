import QtSelection.Geometry.Polygraph.SpecialArrangementBasisCompatibility

/-!
# Freeness of the special preimage

The basis vectors of the extended ground ideal can be removed from the
special-arrangement basis to give a basis of its preimage quotient.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [Fintype κ] [LinearOrder ι]

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι

/-- The quotient by the actual extended arrangement ideal is free under the
same comparisons that construct the special-arrangement basis. -/
theorem specialArrangementPreimage_free_of_pairComparisons {β : Type*}
    (original : Finset ι) (added : Finset κ) (b : Module.Basis β V A) (bound : β → ℕ)
    (hGround : ∀ d, (arrangementIdeal K ι κ (d + 1) original added).restrictScalars V =
      Submodule.span V (b '' {i | bound i ≤ d}))
    (hPair : ∀ p : ι × ι, specialArrangementEliminationComparison K ι κ original added
      (Localization.Away (verticalOpenDenominator K ι (some p))))
    (m₀ : ℕ) (original₀ : Finset ι) (added₀ : Finset κ) (s : Set β)
    (hs : (arrangementIdeal K ι κ m₀ original₀ added₀).restrictScalars V =
      Submodule.span V (b '' s)) :
    let S := SpecialArrangementRing K ι κ original added
    Module.Free V (S ⧸ (arrangementIdeal K ι κ m₀ original₀ added₀).map (algebraMap A S)) := by
  let S := SpecialArrangementRing K ι κ original added
  let H := (arrangementIdeal K ι κ m₀ original₀ added₀).map (algebraMap A S)
  let B := specialArrangementBasisOfPairComparisons K ι κ original added b bound hGround hPair
  have hSpan : H.restrictScalars V = Submodule.span V (B '' {i | i.1 ∈ s}) :=
    specialArrangementBasisOfPairComparisons_span_extendedArrangement K ι κ
      original added b bound hGround hPair m₀ original₀ added₀ s hs
  change Module.Free V (S ⧸ H.restrictScalars V)
  exact Module.Free.of_basis (basisQuotientSpanComplement B _ _ hSpan)

end QtSelection.Geometry.Polygraph
