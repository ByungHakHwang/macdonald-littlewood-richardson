import QtSelection.Geometry.Punctual.CyclicFrame
import QtSelection.Geometry.Punctual.DimensionTrdeg

/-!
# Generators of the fraction field of a framed chart

The chart coordinates are the entries of its two matrices and cyclic vector.
Together with the entries of a generic frame, they generate the fraction
field of the framed chart over any prime quotient of the original chart.
-/

namespace QtSelection.Geometry.Punctual

open MvPolynomial
open MonomialChart.Representable

universe u

noncomputable section

variable {K Q ι : Type u} [Field K] [CommRing Q] [IsDomain Q] [Algebra K Q]

/-- The fraction field obtained by adjoining the entries of a generic frame. -/
abbrev FramedFractionRing (Q ι : Type u) [CommRing Q] [IsDomain Q] :=
  FractionRing (MvPolynomial (ι × ι) Q)

variable [Fintype ι] [DecidableEq ι] {w : ι → ℕ × ℕ}

private theorem intermediateField_eq_top_of_chart_and_frame_of_isFractionRing
    {F : Type u} [Field F] [Algebra (MvPolynomial (ι × ι) Q) F]
    [IsFractionRing (MvPolynomial (ι × ι) Q) F] [Algebra Q F] [Algebra K F]
    [IsScalarTower Q (MvPolynomial (ι × ι) Q) F] [IsScalarTower K Q F]
    (f : CoordinateRing K w →ₐ[K] Q) (hf : Function.Surjective f)
    (E : IntermediateField K F)
    (hx : ∀ i j, algebraMap Q F ((pointOfHom f).x i j) ∈ E)
    (hy : ∀ i j, algebraMap Q F ((pointOfHom f).y i j) ∈ E)
    (hv : ∀ i, algebraMap Q F ((pointOfHom f).vector i) ∈ E)
    (hFrame : ∀ i j, algebraMap (MvPolynomial (ι × ι) Q) F (X (i, j)) ∈ E) :
    E = ⊤ := by
  let P := MvPolynomial (ι × ι) Q
  let h : Q →ₐ[K] F := IsScalarTower.toAlgHom K Q F
  let g := h.comp f
  have hPoint : pointOfHom g = (pointOfHom f).map h.toRingHom := pointOfHom_comp h f
  have hChart (a : CoordinateRing K w) : g a ∈ E.toSubfield := by
    refine chartHom_mem_subfield_of_entries_mem g E.toSubfield E.algebraMap_mem ?_ ?_ ?_ a
    · intro i j
      rw [hPoint]
      exact hx i j
    · intro i j
      rw [hPoint]
      exact hy i j
    · intro i
      rw [hPoint]
      exact hv i
  apply IntermediateField.toSubfield_injective
  change E.toSubfield = ⊤
  refine subfield_eq_top_of_fractionRing_mvPolynomial (σ := ι × ι) (R := Q) E.toSubfield
    ?_ (fun j ↦ hFrame j.1 j.2)
  intro a
  change algebraMap P F (C a) ∈ E.toSubfield
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Q P F]
  obtain ⟨b, rfl⟩ := hf a
  exact hChart b

/-- An intermediate field containing the chart's matrix and vector entries and
the generic frame entries is the entire fraction field. This applies to any
domain quotient of the chart coordinate ring. -/
theorem intermediateField_eq_top_of_chart_and_frame
    (f : CoordinateRing K w →ₐ[K] Q) (hf : Function.Surjective f)
    (E : IntermediateField K (FramedFractionRing Q ι))
    (hx : ∀ i j, algebraMap Q (FramedFractionRing Q ι) ((pointOfHom f).x i j) ∈ E)
    (hy : ∀ i j, algebraMap Q (FramedFractionRing Q ι) ((pointOfHom f).y i j) ∈ E)
    (hv : ∀ i, algebraMap Q (FramedFractionRing Q ι) ((pointOfHom f).vector i) ∈ E)
    (hFrame : ∀ i j, algebraMap (MvPolynomial (ι × ι) Q) (FramedFractionRing Q ι) (X (i, j)) ∈ E) :
    E = ⊤ :=
  intermediateField_eq_top_of_chart_and_frame_of_isFractionRing f hf E hx hy hv hFrame

omit [DecidableEq ι] in
/-- The generic frame contributes `n²` to the transcendence degree. -/
theorem trdeg_framedFractionRing :
    Algebra.trdeg K (FramedFractionRing Q ι) =
      Algebra.trdeg K Q + (Fintype.card ι * Fintype.card ι : ℕ) := by
  rw [trdeg_eq_of_isFractionRing K (MvPolynomial (ι × ι) Q), ← trdeg_add_eq K Q]
  simp [Fintype.card_prod]

omit [DecidableEq ι] in
/-- A bound on a framed fraction field, after removing the frame's `n²`
parameters, bounds the dimension of the original affine domain. -/
theorem ringKrullDim_le_of_trdeg_framedFractionRing_le [Algebra.FiniteType K Q] (d : ℕ)
    (h : Algebra.trdeg K (FramedFractionRing Q ι) ≤
      (d + Fintype.card ι * Fintype.card ι : ℕ)) : ringKrullDim Q ≤ d := by
  obtain ⟨r, hrDim, hrTrdeg⟩ := exists_ringKrullDim_eq_and_trdeg_eq_nat K Q
  rw [trdeg_framedFractionRing, hrTrdeg, ← Nat.cast_add] at h
  have hNat : r + Fintype.card ι * Fintype.card ι ≤ d + Fintype.card ι * Fintype.card ι := by
    exact_mod_cast h
  rw [hrDim]
  exact_mod_cast (Nat.le_of_add_le_add_right hNat)

end

end QtSelection.Geometry.Punctual
