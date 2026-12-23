import QtSelection.Geometry.Polygraph.SpecialArrangementBasisDescent
import QtSelection.Geometry.Polygraph.SpecialArrangementExtendedElimination
import QtSelection.Geometry.Polygraph.SpecialArrangementSeparatedElimination

/-!
# Applying separated elimination comparisons to basis descent

The generic vertical fibre and the vertical open with no omitted pair
already have exact elimination. Only comparisons on the opens with one
omitted pair remain as geometric inputs for the lifted basis.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct nonZeroDivisors

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [Fintype κ] [LinearOrder ι]

local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ
local notation "F" => FractionRing V

/-- The native generic-fibre comparison in the scalar-basis formulation. -/
theorem specialArrangementEliminationComparison_generic (original : Finset ι) (added : Finset κ) :
    specialArrangementEliminationComparison K ι κ original added F := by
  let : Module.Flat V F := IsLocalization.flat F (nonZeroDivisors V)
  apply polynomialEliminationScalarComparison_of_flat V A F
  intro d
  exact specialArrangementElimination_map_eq_on_generic K ι κ (d + 1) original added

/-- On the vertical open with no omitted pair, every difference is a unit. -/
theorem specialArrangementEliminationComparison_none (original : Finset ι) (added : Finset κ) :
    specialArrangementEliminationComparison K ι κ original added
      (Localization.Away (verticalOpenDenominator K ι none)) := by
  let z := verticalOpenDenominator K ι none
  let T := Localization.Away z
  let : Module.Flat V T := IsLocalization.flat T (Submonoid.powers z)
  apply polynomialEliminationScalarComparison_of_flat V A T
  intro d
  apply specialArrangementElimination_map_eq_of_separated K ι κ T
  intro i j hij
  have hUnit {u v : ι} (h : u < v) : IsUnit (algebraMap V T (X u - X v)) := by
    apply IsLocalization.Away.isUnit_of_dvd (S := T) z
    let U : Finset (ι × ι) := Finset.univ.filter fun w ↦ w.1 < w.2 ∧ some w ≠ none
    let δ (w : ι × ι) : V := X w.1 - X w.2
    have hm : (u, v) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, by simp⟩
    change δ (u, v) ∣ ∏ w ∈ U, δ w
    exact Finset.dvd_prod_of_mem δ hm
  rcases lt_or_gt_of_ne hij with h | h
  · exact hUnit h
  · rw [← neg_sub, map_neg]
    exact (hUnit (u := j) (v := i) h).neg

/-- The native lifted basis follows once the comparisons on opens with an
omitted pair have been checked. -/
def specialArrangementBasisOfPairComparisons {β : Type*} (original : Finset ι) (added : Finset κ)
    (b : Module.Basis β V A) (bound : β → ℕ)
    (hGround : ∀ d, (arrangementIdeal K ι κ (d + 1) original added).restrictScalars V =
      Submodule.span V (b '' {i | bound i ≤ d}))
    (hPair : ∀ p : ι × ι, specialArrangementEliminationComparison K ι κ original added
      (Localization.Away (verticalOpenDenominator K ι (some p)))) :
    Module.Basis (Σ i : β, Fin (bound i)) V (SpecialArrangementRing K ι κ original added) :=
  specialArrangementBasisOfVerticalComparisons K ι κ original added b bound hGround
    (specialArrangementEliminationComparison_generic K ι κ original added)
    (fun p ↦ match p with
      | none => specialArrangementEliminationComparison_none K ι κ original added
      | some q => hPair q)

/-- The extended partial elimination comparison after any extension of the
vertical scalars in which all distinct original vertical values are separated. -/
theorem extendedSpecialArrangementElimination_map_eq_of_separated
    (T : Type*) [CommRing T] [Algebra V T]
    (hDistinct : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (algebraMap V T (X i - X j)))
    (d m₀ : ℕ) (original original₀ : Finset ι) (added added₀ : Finset κ) :
    (partialEliminationIdeal (specialArrangementIdeal K ι κ original added ⊔
      (arrangementIdeal K ι κ m₀ original₀ added₀).map Polynomial.C) (d + 1)).map
        (Algebra.TensorProduct.includeRight : A →ₐ[V] T ⊗[V] A) =
      (arrangementIdeal K ι κ m₀ original₀ added₀ ⊔ arrangementIdeal K ι κ (d + 1) original added).map
        (Algebra.TensorProduct.includeRight : A →ₐ[V] T ⊗[V] A) := by
  apply le_antisymm
  · refine (Ideal.map_mono (extendedSpecialArrangement_partialEliminationIdeal_le_common
      K ι κ (d + 1) m₀ original original₀ added added₀)).trans ?_
    rw [sup_comm (arrangementIdeal K ι κ m₀ original₀ added₀)]
    apply ideal_map_le_of_separatedSectionMultiples K ι κ T hDistinct
    intro a ha f
    exact mul_mem_arrangementIdeal_sup_of_supported K ι κ
      (fun g hg ↦ restrict_sectionSeparator_of_ne K ι κ f g hg.symm) ha
  · rw [Ideal.map_sup, sup_le_iff]
    refine ⟨Ideal.map_mono (le_partialEliminationIdeal_sup_map_C _ _ d), ?_⟩
    rw [← specialArrangementElimination_map_eq_of_separated K ι κ T hDistinct (d + 1) original added]
    exact Ideal.map_mono (partialEliminationIdeal_mono le_sup_left (d + 1))

/-- The generic comparison for a special arrangement with a prescribed ground ideal. -/
theorem extendedSpecialArrangementEliminationComparison_generic
    (m₀ : ℕ) (original original₀ : Finset ι) (added added₀ : Finset κ) :
    polynomialEliminationScalarComparison V A F
      (specialArrangementIdeal K ι κ original added ⊔
        (arrangementIdeal K ι κ m₀ original₀ added₀).map Polynomial.C)
      (fun d ↦ arrangementIdeal K ι κ m₀ original₀ added₀ ⊔ arrangementIdeal K ι κ (d + 1) original added) := by
  let : Module.Flat V F := IsLocalization.flat F (nonZeroDivisors V)
  apply polynomialEliminationScalarComparison_of_flat
  intro d
  apply extendedSpecialArrangementElimination_map_eq_of_separated K ι κ F
  intro i j hij
  apply isUnit_iff_ne_zero.mpr
  simpa only [map_zero] using
    (IsFractionRing.injective V F).ne (sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij))

/-- On the scalar fraction fibre, a common cut lies in the sum of the two arrangement ideals. -/
theorem commonArrangementIdeal_map_generic_le_sup
    (m₁ m₂ : ℕ) (o₁ o₂ : Finset ι) (a₁ a₂ : Finset κ) :
    (commonArrangementIdeal m₁ m₂ o₁ o₂ a₁ a₂ K).map
        (Algebra.TensorProduct.includeRight : A →ₐ[V] F ⊗[V] A) ≤
      (arrangementIdeal K ι κ m₁ o₁ a₁ ⊔ arrangementIdeal K ι κ m₂ o₂ a₂).map
        (Algebra.TensorProduct.includeRight : A →ₐ[V] F ⊗[V] A) := by
  apply ideal_map_le_of_separatedSectionMultiples K ι κ F
  · intro i j hij
    apply isUnit_iff_ne_zero.mpr
    simpa only [map_zero] using
      (IsFractionRing.injective V F).ne (sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij))
  · intro a ha f
    exact mul_mem_arrangementIdeal_sup_of_supported K ι κ
      (fun g hg ↦ restrict_sectionSeparator_of_ne K ι κ f g hg.symm) ha

end QtSelection.Geometry.Polygraph
