import QtSelection.Geometry.Polygraph.CoordinateAxes
import QtSelection.Geometry.Polygraph.HomogeneousComponents

/-!
# Lifting spanning sets from the vertical-origin fibre

Descending on vertical degree gives the graded Nakayama argument on the
polygraph. Each vertical generator raises this degree by one.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*)

local notation "A" => CoordinateRing R ι κ

/-- The original vertical variables, as functions on the polygraph. -/
def verticalGenerator (i : ι) : A :=
  Ideal.Quotient.mk _ (X (.inl (i, true)))

@[simp]
theorem verticalCoordinates_X (i : ι) : verticalCoordinates R ι κ (X i) = verticalGenerator R ι κ i := by
  change Ideal.Quotient.mk _ (rename Sum.inl (rename (fun j : ι ↦ (j, true)) (X i))) = _
  rw [rename_X, rename_X]
  rfl

/-- Killing the original vertical variables takes the fibre at the vertical origin. -/
def verticalZeroIdeal : Ideal A := Ideal.span (Set.range (verticalGenerator R ι κ))

local notation "L" => verticalZeroIdeal R ι κ

/-- The original vertical torus acts with weight one on each vertical coordinate. -/
def verticalDegreeWeight (b : Bool) : ℕ := if b then 1 else 0

/-- The vertical component of the given degree. -/
abbrev verticalComponent (d : ℕ) : A →ₗ[R] A :=
  coordinateRingHomogeneousComponent R ι κ verticalDegreeWeight d

local notation "π" => verticalComponent R ι κ

theorem verticalComponent_succ_mul_generator (d : ℕ) (i : ι) (a : A) :
    π (d + 1) (verticalGenerator R ι κ i * a) =
      verticalGenerator R ι κ i * π d a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [verticalGenerator, ← map_mul, coordinateRingHomogeneousComponent_mk,
    coordinateRingHomogeneousComponent_mk, ← map_mul]
  exact congrArg (Ideal.Quotient.mk (relations R ι κ))
    (weightedHomogeneousComponent_mul_X (ambientAxisWeight ι κ verticalDegreeWeight) d
      (.inl (i, true)) p)

theorem verticalComponent_zero_mul_generator (i : ι) (a : A) :
    π 0 (verticalGenerator R ι κ i * a) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [verticalGenerator, ← map_mul, coordinateRingHomogeneousComponent_mk]
  have h : (0 : ℕ) < ambientAxisWeight ι κ verticalDegreeWeight (.inl (i, true)) := Nat.zero_lt_one
  rw [weightedHomogeneousComponent_mul_X_eq_zero _ _ _ h, map_zero]

theorem verticalComponent_zero_of_mem_verticalZeroIdeal {a : A} (ha : a ∈ L) : π 0 a = 0 := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := verticalGenerator R ι κ)).mp ha
  simp only [Finsupp.sum, smul_eq_mul, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_comm, verticalComponent_zero_mul_generator]

theorem verticalComponent_succ_mem_of_mem_verticalZeroIdeal (U : Submodule R A)
    (hmul : ∀ i a, a ∈ U → verticalGenerator R ι κ i * a ∈ U)
    (d : ℕ) (hprev : ∀ a, π d a ∈ U) {a : A} (ha : a ∈ L) : π (d + 1) a ∈ U := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := verticalGenerator R ι κ)).mp ha
  simp only [Finsupp.sum, smul_eq_mul, map_sum]
  apply U.sum_mem
  intro i _
  rw [mul_comm, verticalComponent_succ_mul_generator]
  exact hmul i _ (hprev _)

/-- A submodule preserved by vertical projections and multiplication by original
vertical variables spans if its image spans the vertical-origin fibre. -/
theorem eq_top_of_spans_verticalOrigin (U : Submodule R A)
    (hcomponent : ∀ d a, a ∈ U → π d a ∈ U)
    (hmul : ∀ i a, a ∈ U → verticalGenerator R ι κ i * a ∈ U)
    (horigin : ∀ a, ∃ b ∈ U, a - b ∈ L) : U = ⊤ := by
  have h : ∀ d a, π d a ∈ U := by
    intro d
    induction d with
    | zero =>
      intro a
      obtain ⟨b, hb, hab⟩ := horigin a
      have hz := verticalComponent_zero_of_mem_verticalZeroIdeal R ι κ hab
      rw [map_sub, sub_eq_zero] at hz
      exact hz ▸ hcomponent 0 b hb
    | succ d ih =>
      intro a
      obtain ⟨b, hb, hab⟩ := horigin a
      have hs := verticalComponent_succ_mem_of_mem_verticalZeroIdeal R ι κ U hmul d ih hab
      rw [map_sub] at hs
      rw [← sub_add_cancel (π (d + 1) a) (π (d + 1) b)]
      exact U.add_mem hs (hcomponent (d + 1) b hb)
  apply eq_top_iff.mpr
  intro a _
  obtain ⟨s, hs⟩ := exists_sum_coordinateRingHomogeneousComponent R ι κ verticalDegreeWeight a
  rw [← hs]
  exact U.sum_mem fun d _ ↦ h d a

end QtSelection.Geometry.Polygraph
