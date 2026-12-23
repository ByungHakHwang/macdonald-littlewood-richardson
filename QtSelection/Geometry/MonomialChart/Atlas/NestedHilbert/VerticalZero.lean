import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedPresentations
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTripleLowerDimension
import QtSelection.Geometry.Punctual.IsospectralAxisDimension

/-!
# The vertical-coordinate-zero locus of the ordered nested Hilbert scheme

The chosen coordinates of all ordered labels vanish in the closed
scheme-theoretic pullback. Its source of distinct configurations is a
principal open in the affine space of horizontal coordinates.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial

universe u


variable (K : Type u) [Field K]

/-- The coordinate ring of ordered configurations entirely on the horizontal axis. -/
abbrev orderedVerticalAxisRing (n : ℕ) :=
  OrderedCoordinateRing K n ⧸ orderedAxisIdeal (n := n) K true

local notation "B" => orderedVerticalAxisRing K
local notation "φ" => fun n ↦ orderedAxisInclusion (n := n) K true

private def horizontalCoordinateEval (n : ℕ) :
    OrderedCoordinateRing K n →ₐ[K] MvPolynomial (OrderedLabel.{u} n) K :=
  aeval (fun ib ↦ if ib.2 then 0 else X ib.1)

private theorem orderedVerticalAxisIdeal_le_ker (n : ℕ) :
    orderedAxisIdeal (n := n) K true ≤ RingHom.ker (horizontalCoordinateEval K n).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change horizontalCoordinateEval K n (X (i, true)) = 0
  simp [horizontalCoordinateEval]

private def horizontalCoordinateClass (n : ℕ) :
    MvPolynomial (OrderedLabel.{u} n) K →ₐ[K] B n :=
  aeval (fun i ↦ Ideal.Quotient.mk (orderedAxisIdeal K true) (X (i, false)))

/-- Quotienting by the vertical coordinates leaves a polynomial ring in
one variable per label. -/
def orderedVerticalAxisRingEquiv (n : ℕ) :
    B n ≃ₐ[K] MvPolynomial (OrderedLabel.{u} n) K := by
  let J := orderedAxisIdeal (n := n) K true
  let f := Ideal.Quotient.liftₐ J (horizontalCoordinateEval K n) (orderedVerticalAxisIdeal_le_ker K n)
  let g := horizontalCoordinateClass K n
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    change f (g (X i)) = X i
    rw [show g (X i) = Ideal.Quotient.mk J (X (i, false)) from aeval_X ..]
    change horizontalCoordinateEval K n (X (i, false)) = X i
    simp [horizontalCoordinateEval]
  · have hg : g.comp (horizontalCoordinateEval K n) = Ideal.Quotient.mkₐ K J := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, b⟩
      cases b
      · simp [g, horizontalCoordinateEval, horizontalCoordinateClass]
        rfl
      · have hz : (X (i, true) : OrderedCoordinateRing K n) ∈ J :=
          Ideal.subset_span ⟨i, rfl⟩
        change g (horizontalCoordinateEval K n (X (i, true))) = Ideal.Quotient.mk J _
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
        simp [horizontalCoordinateEval]
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (g.comp (horizontalCoordinateEval K n)) p = Ideal.Quotient.mk J p
    rw [hg]
    rfl

private theorem verticalAxisDistinctProduct_ne_zero (n : ℕ) :
    Ideal.Quotient.mk (orderedAxisIdeal K true) (orderedDistinctXProduct K n) ≠ 0 := by
  intro h
  have hEval : horizontalCoordinateEval K n (orderedDistinctXProduct K n) = 0 := by
    have he := congrArg (orderedVerticalAxisRingEquiv K n) h
    change horizontalCoordinateEval K n (orderedDistinctXProduct K n) = (orderedVerticalAxisRingEquiv K n) 0 at he
    rw [map_zero] at he
    exact he
  rw [orderedDistinctXProduct, map_prod, Finset.prod_eq_zero_iff] at hEval
  obtain ⟨i, _, hi⟩ := hEval
  have he : (X i.val.1 : MvPolynomial (OrderedLabel.{u} n) K) = X i.val.2 := by
    apply sub_eq_zero.mp
    simpa [orderedCoordinateDifference, horizontalCoordinateEval] using hi
  exact i.property (X_injective he)

/-- The principal open in the horizontal-axis configurations where all
horizontal coordinates differ. -/
def orderedVerticalAxisDistinctOpen (n : ℕ) : (Spec (CommRingCat.of (B n))).Opens :=
  PrimeSpectrum.basicOpen (Ideal.Quotient.mk (orderedAxisIdeal K true) (orderedDistinctXProduct K n))

/-- Distinct horizontal coordinates give a distinct ordered plane configuration. -/
theorem orderedVerticalAxisDistinctOpen_le (n : ℕ) :
    orderedVerticalAxisDistinctOpen K n ≤ (φ n) ⁻¹ᵁ orderedDistinctOpen K n := by
  intro x hx
  change Ideal.Quotient.mk (orderedAxisIdeal K true) (orderedDistinctXProduct K n) ∉ x.asIdeal at hx
  have hx' : orderedDistinctXProduct K n ∉ ((φ n) x).asIdeal := hx
  exact basicOpen_orderedDistinctXProduct_le K n hx'

/-- The distinct horizontal-axis configurations have one free coordinate per label. -/
theorem orderedVerticalAxisDistinctOpen_topologicalKrullDim (n : ℕ) :
    topologicalKrullDim (orderedVerticalAxisDistinctOpen K n : Scheme.{u}) =
      (n : WithBot ℕ∞) := by
  let A := B n
  let d := Ideal.Quotient.mk (orderedAxisIdeal K true) (orderedDistinctXProduct K n)
  let e := orderedVerticalAxisRingEquiv K n
  let : IsDomain A := e.toRingEquiv.isDomain_iff.mpr inferInstance
  let j := basicOpenIsoSpecAway (R := CommRingCat.of A) d
  change topologicalKrullDim (Scheme.Opens.toScheme (X := Spec (CommRingCat.of A))
    (PrimeSpectrum.basicOpen d)) = _
  rw [j.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _]
  change topologicalKrullDim (PrimeSpectrum (Localization.Away d)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Punctual.ringKrullDim_away_eq_of_ne_zero K A (verticalAxisDistinctProduct_ne_zero K n)]
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp [Nat.card_eq_fintype_card]

variable [Algebra ℚ K] (k : ℕ)

local notation "Y" => orderedNestedFirstScheme K k
local notation "a" => orderedNestedFirstFullOrder K k
local notation "g" => orderedNestedFirstToLarge K k
local notation "axis" => orderedAxisInclusion K (n := k + 2) true

/-- The closed locus of the ordered nested scheme where every vertical
coordinate of the larger ordered tuple vanishes. -/
abbrev orderedNestedVerticalZero : Scheme.{u} := pullback (a) (axis)

/-- Include the vertical-coordinate-zero locus into the ordered nested scheme. -/
abbrev orderedNestedVerticalZeroInclusion : orderedNestedVerticalZero K k ⟶ Y :=
  pullback.fst (a) (axis)

/-- The ordered points on the axis supplied by a flag in the locus. -/
abbrev orderedNestedVerticalZeroToAxis : orderedNestedVerticalZero K k ⟶
    Spec (CommRingCat.of (B (k + 2))) :=
  pullback.snd (a) (axis)

private instance orderedVerticalAxisInclusion_isClosedImmersion (n : ℕ) :
    IsClosedImmersion (φ n) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

instance orderedNestedVerticalZeroInclusion_isClosedImmersion :
    IsClosedImmersion (orderedNestedVerticalZeroInclusion K k) := by
  infer_instance

@[reassoc]
theorem orderedNestedVerticalZero_ordered :
    orderedNestedVerticalZeroInclusion K k ≫ a = orderedNestedVerticalZeroToAxis K k ≫ axis :=
  pullback.condition

end QtSelection.Geometry.MonomialChart.Atlas
