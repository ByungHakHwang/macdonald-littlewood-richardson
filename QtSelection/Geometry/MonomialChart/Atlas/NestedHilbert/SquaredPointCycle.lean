import QtSelection.Geometry.CycleForm.PlaneBlocks
import QtSelection.Geometry.IdealTangent.AffineFamily
import QtSelection.Geometry.Punctual.TranslationCycle

/-!
# Characteristic cycle of a family contained in a doubled point
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial QuadraticChart CycleForm

universe u

/-- When the square of a point ideal vanishes on a finite plane family,
its characteristic cycle is supported at that point with its full length. -/
theorem planeFamilyForm_eq_replicate_of_pointIdeal_sq_le {K : Type u} [Field K] {n : ℕ}
    (F : AffineFamily PlaneVar K n) (p : K × K)
    (h : (RingHom.ker (aeval (planeTranslationValue p)).toRingHom) ^ 2 ≤ F.ideal) :
    planeFamilyForm F = cyclePolynomial (Multiset.replicate n p) := by
  let A := Plane (R := K) ⧸ F.ideal
  let B := Module.finBasisOfFinrankEq K A F.finrank_quotient
  let q := Ideal.Quotient.mk F.ideal
  let z (i : PlaneVar) : A := q (X i - C (planeTranslationValue p i))
  have hqC (c : K) : q (C c) = algebraMap K A c := by
    rw [← MvPolynomial.algebraMap_eq]
    exact (Ideal.Quotient.mkₐ K F.ideal).commutes c
  have hShift (i : PlaneVar) : q (X i) = z i + algebraMap K A (planeTranslationValue p i) := by
    dsimp only [z]
    rw [map_sub, hqC, sub_add_cancel]
  have hSquare (i : PlaneVar) : z i ^ 2 = 0 := by
    have hKer : X i - C (planeTranslationValue p i) ∈
        RingHom.ker (aeval (planeTranslationValue p)).toRingHom := by
      simp [RingHom.mem_ker]
    dsimp only [z]
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact h (Ideal.pow_mem_pow hKer 2)
  let M := Algebra.leftMulMatrix B
  have hNil (i : PlaneVar) : IsNilpotent (M (z i)) :=
    ⟨2, by rw [← map_pow, hSquare, map_zero]⟩
  have hComm : Commute (M (z .x)) (M (z .y)) := (Commute.all _ _).map M
  change planeQuotientForm F.ideal = _
  rw [planeQuotientForm_eq_of_basis F.ideal B]
  change formOfAlgebra B (q (X .x)) (q (X .y)) = _
  rw [hShift .x, hShift .y]
  simp only [formOfAlgebra, map_add, AlgHom.commutes, planeTranslationValue]
  change form (M (z .x) + Matrix.scalar (Fin n) p.1)
    (M (z .y) + Matrix.scalar (Fin n) p.2) = _
  rw [form_punctual p _ _ hComm (hNil .x) (hNil .y)]
  simp only [Fintype.card_fin, cyclePolynomial, Multiset.map_replicate, Multiset.prod_replicate]

end QtSelection.Geometry.MonomialChart.Atlas
