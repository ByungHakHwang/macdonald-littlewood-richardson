import QtSelection.Geometry.Polygraph.SpecialArrangementSeparatedComparisons
import QtSelection.Geometry.Polygraph.VerticalExtendedIdealPresentation
import QtSelection.Geometry.Polygraph.VerticalPolynomialRadical

/-!
# Reduced extended quotients on the generic vertical fibre

The reduced common-cut relation ideal has the same bounded leading
coefficients as the scheme-theoretic extended relation ideal after
separating the original vertical coordinates. Equality of the ideals
follows by cancelling leading coefficients.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [Fintype κ] [LinearOrder ι]

local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ
local notation "F" => FractionRing V

instance specialArrangementGroundExtendedIdeal_isTwoSided
    (m₀ : ℕ) (original original₀ : Finset ι) (added added₀ : Finset κ) :
    let S := SpecialArrangementRing K ι κ original added
    ((arrangementIdeal K ι κ m₀ original₀ added₀).map (algebraMap A S)).IsTwoSided :=
by
  dsimp only
  constructor
  intro a b ha
  let J := specialArrangementIdeal K ι κ original added
  have h : a * b = b * a := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) b
    rw [← map_mul, ← map_mul, mul_comm p q]
  rw [h]
  exact Ideal.mul_mem_left _ b ha

/-- The native quotient by an extended ground arrangement is reduced on
the generic vertical fibre. -/
theorem specialArrangementExtendedQuotient_generic_isReduced
    (m₀ : ℕ) (original original₀ : Finset ι) (added added₀ : Finset κ) :
    let S := SpecialArrangementRing K ι κ original added
    IsReduced (F ⊗[V] (S ⧸ (arrangementIdeal K ι κ m₀ original₀ added₀).map (algebraMap A S))) := by
  let J := specialArrangementIdeal K ι κ original added
  let I := arrangementIdeal K ι κ m₀ original₀ added₀
  let L := reducedExtendedSpecialArrangementIdeal K ι κ m₀ original original₀ added added₀
  apply polynomialExtendedIdealScalarBaseChange_isReduced_of_mapped_radical V A F J I
  apply polynomialIdeal_map_generic_isRadical_of_elimination_le V A (L := L)
  · exact extendedSpecialArrangementIdeal_le_reduced K ι κ m₀ original original₀ added added₀
  · exact reducedExtendedSpecialArrangementIdeal_isRadical K ι κ m₀ original original₀ added added₀
  · intro m
    cases m with
    | zero => simp
    | succ d =>
      let e : A →ₐ[V] F ⊗[V] A := Algebra.TensorProduct.includeRight
      have hDistinct ⦃i j : ι⦄ (hij : i ≠ j) : IsUnit (algebraMap V F (X i - X j)) := by
        apply isUnit_iff_ne_zero.mpr
        simpa only [map_zero] using
          (IsFractionRing.injective V F).ne (sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij))
      have hEq := extendedSpecialArrangementElimination_map_eq_of_separated K ι κ F hDistinct
        d m₀ original original₀ added added₀
      change (partialEliminationIdeal L (d + 1)).map e.toRingHom ≤
        (partialEliminationIdeal (J ⊔ I.map Polynomial.C) (d + 1)).map e.toRingHom
      change (partialEliminationIdeal (J ⊔ I.map Polynomial.C) (d + 1)).map e.toRingHom =
        (I ⊔ arrangementIdeal K ι κ (d + 1) original added).map e.toRingHom at hEq
      rw [hEq]
      refine (Ideal.map_mono (reducedExtendedSpecialArrangement_partialEliminationIdeal_le_common
        K ι κ (d + 1) m₀ original original₀ added added₀)).trans ?_
      rw [sup_comm I]
      exact commonArrangementIdeal_map_generic_le_sup K ι κ (d + 1) m₀ original original₀ added added₀

end QtSelection.Geometry.Polygraph
