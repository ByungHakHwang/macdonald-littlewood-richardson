import QtSelection.Geometry.Polygraph.SpecialArrangementGenericReduced
import QtSelection.Geometry.Polygraph.VerticalExtendedIdealBasis

/-!
# Extended ideals in the descended special-arrangement basis
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [Fintype κ] [LinearOrder ι]

local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ

/-- Once the omitted-pair comparisons give the global basis, every ground
arrangement ideal is still a selected span after extension to the special arrangement. -/
theorem specialArrangementBasisOfPairComparisons_span_extendedArrangement {β : Type*}
    (original : Finset ι) (added : Finset κ)
    (b : Module.Basis β V A) (bound : β → ℕ)
    (hGround : ∀ d, (arrangementIdeal K ι κ (d + 1) original added).restrictScalars V =
      Submodule.span V (b '' {i | bound i ≤ d}))
    (hPair : ∀ p : ι × ι, specialArrangementEliminationComparison K ι κ original added
      (Localization.Away (verticalOpenDenominator K ι (some p))))
    (m₀ : ℕ) (original₀ : Finset ι) (added₀ : Finset κ) (s : Set β)
    (hs : (arrangementIdeal K ι κ m₀ original₀ added₀).restrictScalars V = Submodule.span V (b '' s)) :
    ((arrangementIdeal K ι κ m₀ original₀ added₀).map
      (algebraMap A (SpecialArrangementRing K ι κ original added))).restrictScalars V =
      Submodule.span V ((specialArrangementBasisOfPairComparisons K ι κ original added b bound hGround hPair) ''
        {i | i.1 ∈ s}) := by
  let J := specialArrangementIdeal K ι κ original added
  let B := specialArrangementBasisOfPairComparisons K ι κ original added b bound hGround hPair
  let ground := fun d ↦ arrangementIdeal K ι κ (d + 1) original added
  have hB (i : Σ j : β, Fin (bound j)) :
      B i = Ideal.Quotient.mk J (Polynomial.monomial i.2.val (b i.1)) := by
    simp only [B, J, specialArrangementBasisOfPairComparisons, specialArrangementBasisOfVerticalComparisons_apply]
  exact polynomialQuotientBasis_span_extendedIdeal_of_generic V A b bound J ground B hB hGround
    (specialArrangementEliminationComparison_generic K ι κ original added)
    (arrangementIdeal K ι κ m₀ original₀ added₀) s hs
    (extendedSpecialArrangementEliminationComparison_generic K ι κ m₀ original original₀ added added₀)

/-- Under the omitted-pair comparisons, the native extended arrangement
ideal is radical and its quotient has the complementary vertical basis. -/
theorem specialArrangementBasisOfPairComparisons_extendedQuotient_isReduced {β : Type*}
    (original : Finset ι) (added : Finset κ)
    (b : Module.Basis β V A) (bound : β → ℕ)
    (hGround : ∀ d, (arrangementIdeal K ι κ (d + 1) original added).restrictScalars V =
      Submodule.span V (b '' {i | bound i ≤ d}))
    (hPair : ∀ p : ι × ι, specialArrangementEliminationComparison K ι κ original added
      (Localization.Away (verticalOpenDenominator K ι (some p))))
    (m₀ : ℕ) (original₀ : Finset ι) (added₀ : Finset κ) (s : Set β)
    (hs : (arrangementIdeal K ι κ m₀ original₀ added₀).restrictScalars V = Submodule.span V (b '' s)) :
    let Q := SpecialArrangementRing K ι κ original added
    IsReduced (Q ⧸ (arrangementIdeal K ι κ m₀ original₀ added₀).map (algebraMap A Q)) := by
  let Q := SpecialArrangementRing K ι κ original added
  let I := (arrangementIdeal K ι κ m₀ original₀ added₀).map (algebraMap A Q)
  let B := specialArrangementBasisOfPairComparisons K ι κ original added b bound hGround hPair
  let : IsReduced (FractionRing V ⊗[V] (Q ⧸ I)) :=
    specialArrangementExtendedQuotient_generic_isReduced K ι κ m₀ original original₀ added added₀
  have hSpan : I.restrictScalars V = Submodule.span V (B '' {i | i.1 ∈ s}) :=
    specialArrangementBasisOfPairComparisons_span_extendedArrangement K ι κ original added b bound
      hGround hPair m₀ original₀ added₀ s hs
  let U := Q ⧸ I
  have complementBasis : Module.Basis {i : Σ j : β, Fin (bound j) // i.1 ∉ s} V U := by
    change Module.Basis {i : Σ j : β, Fin (bound j) // i.1 ∉ s} V (Q ⧸ I.restrictScalars V)
    exact basisQuotientSpanComplement B _ _ hSpan
  let : Module.Free V U := Module.Free.of_basis complementBasis
  let e : U →ₐ[V] FractionRing V ⊗[V] U := Algebra.TensorProduct.includeRight
  exact isReduced_of_injective e.toRingHom
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective V (FractionRing V)))

end QtSelection.Geometry.Polygraph
