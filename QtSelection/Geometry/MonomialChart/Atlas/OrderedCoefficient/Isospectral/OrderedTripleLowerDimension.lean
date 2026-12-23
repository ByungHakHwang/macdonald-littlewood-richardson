import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTripleDistinct
import QtSelection.Geometry.Punctual.GenericDimension

/-!
# Dimension of the distinct ordered locus

The nonempty principal open where all first coordinates differ has the full
dimension of the ordered affine space. The distinct open in the actual
ordered triple is isomorphic to the ordered configuration space.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K]

/-- The product of the differences of first coordinates across all unequal labels. -/
def orderedDistinctXProduct (n : ℕ) : OrderedCoordinateRing K n :=
  ∏ ij : {ij : OrderedLabel.{u} n × OrderedLabel.{u} n // ij.1 ≠ ij.2},
    orderedCoordinateDifference K ij.val.1 ij.val.2 false

/-- Each factor in the distinct-coordinate product is a difference of different variables. -/
theorem orderedDistinctXProduct_ne_zero (n : ℕ) : orderedDistinctXProduct K n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ij _ h
  exact ij.property (congrArg Prod.fst (MvPolynomial.X_injective (sub_eq_zero.mp h)))

/-- Inverting the product of first-coordinate differences puts all ordered
labels at pairwise distinct points. -/
theorem basicOpen_orderedDistinctXProduct_le (n : ℕ) :
    (PrimeSpectrum.basicOpen (orderedDistinctXProduct K n) : (orderedPointSpace K n).Opens) ≤
      orderedDistinctOpen K n := by
  intro x hx
  change orderedDistinctXProduct K n ∉ x.asIdeal at hx
  refine (mem_orderedDistinctOpen_iff K x).mpr fun i j hij ↦ Or.inl (fun hm ↦ hx ?_)
  have hd := Finset.dvd_prod_of_mem
    (fun ij : {ij : OrderedLabel.{u} n × OrderedLabel.{u} n // ij.1 ≠ ij.2} ↦
      orderedCoordinateDifference K ij.val.1 ij.val.2 false)
    (Finset.mem_univ ⟨(i, j), hij⟩)
  exact Ideal.mem_of_dvd x.asIdeal hd hm

private theorem orderedPointSpace_topologicalKrullDim (n : ℕ) :
    topologicalKrullDim (orderedPointSpace K n) = ((2 * n : ℕ) : WithBot ℕ∞) := by
  change topologicalKrullDim (PrimeSpectrum (OrderedCoordinateRing K n)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp [Nat.card_eq_fintype_card, mul_comm]

private theorem orderedDistinctXOpen_topologicalKrullDim (n : ℕ) :
    topologicalKrullDim (Scheme.Opens.toScheme (X := orderedPointSpace K n)
      (PrimeSpectrum.basicOpen (orderedDistinctXProduct K n))) = ((2 * n : ℕ) : WithBot ℕ∞) := by
  let e := basicOpenIsoSpecAway (R := CommRingCat.of (OrderedCoordinateRing K n))
    (orderedDistinctXProduct K n)
  rw [e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _]
  change topologicalKrullDim (PrimeSpectrum (Localization.Away (orderedDistinctXProduct K n))) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Punctual.ringKrullDim_away_eq_of_ne_zero K (OrderedCoordinateRing K n)
      (orderedDistinctXProduct_ne_zero K n)]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans
    (orderedPointSpace_topologicalKrullDim K n)

/-- The space of distinct ordered configurations has dimension twice the number of labels. -/
theorem orderedDistinctOpen_topologicalKrullDim (n : ℕ) :
    topologicalKrullDim (orderedDistinctOpen K n : Scheme) = ((2 * n : ℕ) : WithBot ℕ∞) := by
  apply le_antisymm
  · rw [← orderedPointSpace_topologicalKrullDim K n]
    exact (orderedDistinctOpen K n).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le
  · rw [← orderedDistinctXOpen_topologicalKrullDim K n]
    let U : (orderedPointSpace K n).Opens := PrimeSpectrum.basicOpen (orderedDistinctXProduct K n)
    let V := orderedDistinctOpen K n
    have h : (U : Set (orderedPointSpace K n)) ⊆ (V : Set (orderedPointSpace K n)) :=
      basicOpen_orderedDistinctXProduct_le K n
    exact (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

variable [Algebra ℚ K] [IsAlgClosed K] {n m : ℕ}

/-- The distinct open of the actual ordered triple has the expected dimension. -/
theorem orderedUnionTripleDistinct_topologicalKrullDim (hn : 0 < n) (hm : 0 < m)
    (h : 0 < n + m) : topologicalKrullDim (orderedUnionTripleDistinctOpen K hn hm h : Scheme) =
      ((2 * (n + m) : ℕ) : WithBot ℕ∞) :=
  ((orderedUnionTripleDistinctIso K hn hm h).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
    (orderedDistinctOpen_topologicalKrullDim K (n + m))

/-- The actual ordered triple has dimension at least twice the number of labels. -/
theorem orderedUnionTriple_topologicalKrullDim_ge (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m) :
    ((2 * (n + m) : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (orderedUnionTriple K hn hm h) := by
  rw [← orderedUnionTripleDistinct_topologicalKrullDim K hn hm h]
  exact (orderedUnionTripleDistinctOpen K hn hm h).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

end QtSelection.Geometry.MonomialChart.Atlas
