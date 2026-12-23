import QtSelection.Geometry.Polygraph.GradedNakayama

/-!
# Coefficient multiplication and homogeneous polygraph functions
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

private theorem weightedComponent_mul_homogeneous {R σ : Type*} [CommRing R]
    (w : σ → ℕ) (d n : ℕ) (a : MvPolynomial σ R) {b : MvPolynomial σ R}
    (hb : b.IsWeightedHomogeneous w n) :
    weightedHomogeneousComponent w d (a * b) =
      if d < n then 0 else weightedHomogeneousComponent w (d - n) a * b := by
  classical
  induction a using MvPolynomial.induction_on' with
  | monomial e a =>
    have hx := isWeightedHomogeneous_monomial w e a rfl
    rw [weightedHomogeneousComponent_of_mem (hx.mul hb), weightedHomogeneousComponent_of_mem hx]
    by_cases h : d < n
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h]
      have e₀ : d = Finsupp.weight w e + n ↔ d - n = Finsupp.weight w e := by omega
      by_cases hd : d = Finsupp.weight w e + n
      · rw [ite_eq_left hd, ite_eq_left (e₀.mp hd)]
      · rw [ite_eq_right hd, ite_eq_right (fun he ↦ hd (e₀.mpr he)), zero_mul]
  | add p q hp hq =>
    simp only [add_mul, map_add, hp, hq]
    split_ifs <;> simp

variable (R : Type*) [CommRing R] (ι κ : Type*)

local notation "A" => CoordinateRing R ι κ
local notation "V" => VerticalRing R ι

/-- A homogeneous factor shifts projections in the quotient grading. -/
theorem coordinateRingComponent_mul_homogeneous (w : Bool → ℕ) (d n : ℕ) (a b : A)
    (hb : coordinateRingHomogeneousComponent R ι κ w n b = b) :
    coordinateRingHomogeneousComponent R ι κ w d (a * b) =
      if d < n then 0 else coordinateRingHomogeneousComponent R ι κ w (d - n) a * b := by
  apply toSections_injective R ι κ
  funext f
  change restrict R ι κ f (coordinateRingHomogeneousComponent R ι κ w d (a * b)) =
    restrict R ι κ f (if d < n then 0 else coordinateRingHomogeneousComponent R ι κ w (d - n) a * b)
  have hbf : (restrict R ι κ f b).IsWeightedHomogeneous (orderedAxisWeight ι w) n := by
    rw [← hb, restrict_coordinateRingHomogeneousComponent]
    exact weightedHomogeneousComponent_isWeightedHomogeneous n _
  rw [restrict_coordinateRingHomogeneousComponent, map_mul,
    weightedComponent_mul_homogeneous _ _ _ _ hbf]
  split_ifs
  · rw [map_zero]
  · rw [map_mul, restrict_coordinateRingHomogeneousComponent]

/-- Vertical projection on a scalar agrees with the ordinary homogeneous projection
on the polynomial of vertical coefficients. -/
theorem verticalComponent_verticalCoordinates (d : ℕ) (c : V) :
    verticalComponent R ι κ d (verticalCoordinates R ι κ c) =
      verticalCoordinates R ι κ (homogeneousComponent d c) := by
  let f : ι → (ι × Bool) ⊕ (κ × Bool) := fun i ↦ .inl (i, true)
  change (verticalComponent R ι κ d) (Ideal.Quotient.mk _ (rename Sum.inl (rename (fun i : ι ↦
    (i, true)) c))) = Ideal.Quotient.mk _ (rename Sum.inl (rename (fun i : ι ↦
    (i, true)) (homogeneousComponent d c)))
  rw [rename_rename, rename_rename, verticalComponent, coordinateRingHomogeneousComponent_mk]
  exact congrArg (Ideal.Quotient.mk (relations R ι κ))
    (weightedHomogeneousComponent_rename f (ambientAxisWeight ι κ verticalDegreeWeight) d c)

local notation "π" => verticalComponent R ι κ

private instance coordinateRing_verticalScalarTower : IsScalarTower R V A :=
  IsScalarTower.of_algebraMap_eq fun r ↦ ((verticalCoordinates R ι κ).commutes r).symm

/-- A vertical span of vertical-homogeneous functions is preserved by each
vertical projection. -/
theorem verticalComponent_mem_span {β : Type*} (b : β → A) (v : β → ℕ)
    (hb : ∀ i, π (v i) (b i) = b i) (d : ℕ) {a : A}
    (ha : a ∈ Submodule.span V (Set.range b)) :
    π d a ∈ Submodule.span V (Set.range b) := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := b)).mp ha
  simp only [Finsupp.sum, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [Algebra.smul_def]
  change coordinateRingHomogeneousComponent R ι κ verticalDegreeWeight d
    (verticalCoordinates R ι κ (c i) * b i) ∈ Submodule.span V (Set.range b)
  rw [coordinateRingComponent_mul_homogeneous _ _ _ _ d _ _ _ (hb i)]
  split_ifs
  · exact Submodule.zero_mem _
  · rw [show coordinateRingHomogeneousComponent R ι κ verticalDegreeWeight (d - v i) =
      verticalComponent R ι κ (d - v i) from rfl, verticalComponent_verticalCoordinates]
    change algebraMap V A (homogeneousComponent (d - v i) (c i)) * b i ∈ _
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Vertical-homogeneous generators of the vertical-origin fibre generate
over the whole polynomial ring of vertical coefficients. -/
theorem verticalSpan_eq_top_of_spans_origin {β : Type*} (b : β → A) (v : β → ℕ)
    (hb : ∀ i, π (v i) (b i) = b i)
    (horigin : Submodule.span R (Set.range fun i ↦ Ideal.Quotient.mk
      (verticalZeroIdeal R ι κ) (b i)) = ⊤) :
    Submodule.span V (Set.range b) = ⊤ := by
  let U := Submodule.span V (Set.range b)
  let q := (Ideal.Quotient.mkₐ R (verticalZeroIdeal R ι κ)).toLinearMap
  have hmap : Submodule.map q (U.restrictScalars R) = ⊤ := by
    apply top_unique
    rw [← horigin]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  have hU := eq_top_of_spans_verticalOrigin R ι κ (U.restrictScalars R)
    (fun d a ha ↦ verticalComponent_mem_span R ι κ b v hb d ha) ?_ ?_
  · apply top_unique
    intro a _
    change a ∈ U.restrictScalars R
    rw [hU]
    trivial
  · intro i a ha
    rw [← verticalCoordinates_X]
    change algebraMap V A (X i) * a ∈ U
    rw [← Algebra.smul_def]
    exact U.smul_mem _ ha
  · intro a
    have hqa : q a ∈ Submodule.map q (U.restrictScalars R) := by rw [hmap]; trivial
    obtain ⟨x, hx, he⟩ := hqa
    refine ⟨x, hx, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change q (a - x) = 0
    rw [map_sub, he, sub_self]

end QtSelection.Geometry.Polygraph
