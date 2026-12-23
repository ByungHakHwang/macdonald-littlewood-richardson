import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalDiagonalDimension
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroCompatibleRegularity

/-!
# Regularity of the vertical differences on the ordered nested source
-/

noncomputable section

open AlgebraicGeometry CategoryTheory RingTheory.Sequence

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)

/-- On affine source charts, the open complement of the actual diagonal
is defined by the same difference equations as its regular sequence. -/
theorem orderedNestedVerticalOffDiagonalOpen_preimage_eq_iSup_basicOpen
    {A : Type u} [CommRing A] (c : Spec (CommRingCat.of A) ⟶ orderedNestedFirstScheme K k) :
    c ⁻¹ᵁ orderedNestedVerticalOffDiagonalOpen K k =
      ⨆ i, PrimeSpectrum.basicOpen (orderedNestedChartVerticalDifference K k c i) := by
  let a := orderedNestedFirstFullOrder K k
  change (c ≫ a) ⁻¹ᵁ orderedVerticalOffDiagonalOpen K (k + 1) = _
  rw [orderedVerticalOffDiagonalOpen_preimage_eq_iSup_basicOpen]
  congr 1
  funext i
  congr 1
  exact map_sub _ _ _

variable [Flat (orderedNestedFirstToNested K k)]

/-- The source diagonal equations are regular at all their common zeros
on an affine chart whose components have the expected dimension. -/
theorem orderedNestedChartVerticalDifference_isRegular_atPrime_of_flat
    {A : Type u} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (c : Spec (CommRingCat.of A) ⟶ orderedNestedFirstScheme K k) [IsOpenImmersion c]
    (hComponent : ∀ q ∈ minimalPrimes A, ((2 * ((k + 1) + 1) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ q))
    (p : Ideal A) [p.IsPrime] (hp : orderedNestedChartVerticalDiagonalIdeal K k c ≤ p) :
    IsRegular (Localization.AtPrime p) ((List.ofFn (orderedNestedChartVerticalDifference K k c)).map
      (algebraMap A (Localization.AtPrime p))) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : Infinite K := Infinite.of_injective (fun j : ℕ ↦ (j : K)) Nat.cast_injective
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  apply QtSelection.Algebra.isRegular_atPrime_of_length_le_height_of_localDepth_eq_krullDim
    (K := K) (List.ofFn (orderedNestedChartVerticalDifference K k c)) p
  · rwa [← orderedNestedChartVerticalDiagonalIdeal_eq_ofList]
  · rw [List.length_ofFn, ← orderedNestedChartVerticalDiagonalIdeal_eq_ofList]
    apply le_idealHeight_of_component_dim (K := K) _ (k + 1) (k + 3)
    · have he : k + 1 + (k + 3) = 2 * ((k + 1) + 1) := by omega
      simpa only [he] using hComponent
    · exact orderedNestedChartVerticalDiagonalIdeal_quotient_dim_le K k c (k + 3)
        (orderedNestedVerticalDiagonal_topologicalKrullDim_le K k)
  · intro q _
    exact atPrime_depth_eq_ringKrullDim_of_openAffine c q
      (orderedNestedFirst_stalk_depth_eq_krullDim_of_flat K k (c ⟨q, inferInstance⟩))

/-- On the compatible affine cover the diagonal differences are regular
under flatness of the finite ordered-to-ordinary projection. -/
theorem orderedNestedCompatibleChartVerticalDifference_isRegular_atPrime_of_flat
    (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
    (hDE : D.down.val.cells ⊆ E.down.val.cells)
    (p : Ideal (orderedNestedCompatibleChartRing K k D E)) [p.IsPrime]
    (hp : orderedNestedChartVerticalDiagonalIdeal K k (orderedNestedCompatibleChartInclusion K k D E) ≤ p) :
    IsRegular (Localization.AtPrime p)
      ((List.ofFn (orderedNestedChartVerticalDifference K k (orderedNestedCompatibleChartInclusion K k D E))).map
        (algebraMap (orderedNestedCompatibleChartRing K k D E) (Localization.AtPrime p))) :=
  orderedNestedChartVerticalDifference_isRegular_atPrime_of_flat K k
    (orderedNestedCompatibleChartInclusion K k D E)
    (fun q hq ↦ (orderedNestedCompatibleChartRing_component_dim K k D E hDE q hq).ge) p hp

end QtSelection.Geometry.MonomialChart.Atlas
