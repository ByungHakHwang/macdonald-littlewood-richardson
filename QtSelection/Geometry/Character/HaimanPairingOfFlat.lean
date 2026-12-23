import QtSelection.Geometry.Character.ChartFiberAllocationRelabel
import QtSelection.Geometry.Character.ChartFiberBinaryPairing
import QtSelection.Geometry.Character.HaimanPairingChart

/-!
# Perfect alternation from flatness and the punctual socle condition

Geometric fibres reduce to punctual fibres by the exact binary allocation
factorization. The punctual Gorenstein condition gives the base of this
induction. Over the finite flat chart the fibrewise pairings give the
perfect alternating pairing on the full ordered algebra.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open Column MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]

/-- The exact disjoint-union factorization gives the binary transfer of perfect
alternating pairings between actual isospectral fibres. -/
theorem orderedAlternationDisjointTransfer_proved : orderedAlternationDisjointTransfer K := by
  intro n m hn hm F G hC _ _ _ _ _ hFperfect hGperfect h J _ _ hJFamily
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨D₀, hD₀, hBasisD⟩ := F.exists_field_ferrers_basis
  obtain ⟨E₀, hE₀, hBasisE⟩ := G.exists_field_ferrers_basis
  let D : FerrersIndex.{u} n := ⟨⟨D₀, hD₀⟩⟩
  let E : FerrersIndex.{u} m := ⟨⟨E₀, hE₀⟩⟩
  let bD := hasMonomialBasis_ferrersWords D hBasisD
  let bE := hasMonomialBasis_ferrersWords E hBasisE
  let d := basisChartPoint (S := K) F D bD
  let e := basisChartPoint (S := K) G E bE
  let : Algebra (CoordinateRing K (ferrersWords D)) K := d.toRingHom.toAlgebra
  let : Algebra (CoordinateRing K (ferrersWords E)) K := e.toRingHom.toAlgebra
  let : IsScalarTower K (CoordinateRing K (ferrersWords D)) K := IsScalarTower.of_algebraMap_eq
    (R := K) (S := CoordinateRing K (ferrersWords D)) (A := K) fun x ↦ (d.commutes x).symm
  let : IsScalarTower K (CoordinateRing K (ferrersWords E)) K := IsScalarTower.of_algebraMap_eq
    (R := K) (S := CoordinateRing K (ferrersWords E)) (A := K) fun x ↦ (e.commutes x).symm
  have hD : Spec.algebraMap (CoordinateRing K (ferrersWords D)) K ≫ ferrersChartInclusion K hn D =
      familyToFerrers (S := K) hn F := (familyToFerrers_of_basis hn F D bD).symm
  have hE : Spec.algebraMap (CoordinateRing K (ferrersWords E)) K ≫ ferrersChartInclusion K hm E =
      familyToFerrers (S := K) hm G := (familyToFerrers_of_basis hm G E bE).symm
  have hJ : Spec.algebraMap (CoordinateRing K (ferrersWords J)) K ≫ ferrersChartInclusion K h J =
      familyToFerrers (S := K) h (F.disjointUnion G hC) := by
    rw [← hJFamily, chartAffineFamily_toFerrers]
    rfl
  have hDFamily : chartAffineFamily (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) K)
      (by simp : Fintype.card (OrderedLabel.{u} n) = n) = F := by
    apply AffineFamily.ext
    exact basisChartPoint_ideal (S := K) F D bD
  have hEFamily : chartAffineFamily (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords E)) K)
      (by simp : Fintype.card (OrderedLabel.{u} m) = m) = G := by
    apply AffineFamily.ext
    exact basisChartPoint_ideal (S := K) G E bE
  obtain ⟨τ₁, ⟨hτ₁, hPerfect₁⟩, -⟩ := hFperfect hn D hDFamily
  obtain ⟨τ₂, ⟨hτ₂, hPerfect₂⟩, -⟩ := hGperfect hm E hEFamily
  obtain ⟨τ₀, hτ₀⟩ := reducedOrderedChart_alternate_descends_charZero K J h
  have hV₁ : Function.Injective (fun r : CoordinateRing K (ferrersWords D) ↦
      r • reducedOrderedChartVandermonde K D hn) := by
    let : IsDomain (CoordinateRing K (ferrersWords D)) := ferrersChart_isDomain_of_isIntegral K D hn
    exact reducedOrderedChartVandermonde_faithful_of_domain_grid K D hn
  have hV₂ : Function.Injective (fun r : CoordinateRing K (ferrersWords E) ↦
      r • reducedOrderedChartVandermonde K E hm) := by
    let : IsDomain (CoordinateRing K (ferrersWords E)) := ferrersChart_isDomain_of_isIntegral K E hm
    exact reducedOrderedChartVandermonde_faithful_of_domain_grid K E hm
  obtain ⟨a, ha, b, hb, hab⟩ := hC.exists
  let f₀ := chartFiberCanonicalBlockHom K hn hm h F G hC a b ha hb hab D E J hD hE hJ
  refine ⟨τ₀, ⟨hτ₀, ?_⟩, fun τ hτ ↦ ?_⟩
  · apply orderedChartFiberAlternate_pairing_bijective_of_binary_allocation K K D E J hn hm h
      τ₁ τ₂ τ₀ hτ₁ hτ₂ hτ₀ hV₁ hV₂ hPerfect₁ hPerfect₂ f₀
      (chartFiberCanonicalBlockHom_coord_first K hn hm h F G hC a b ha hb hab D E J hD hE hJ)
      (chartFiberCanonicalBlockHom_coord_second K hn hm h F G hC a b ha hb hab D E J hD hE hJ)
      (chartFiberCanonicalBlockHom_isOpenImmersion K hn hm h F G hC a b ha hb hab D E J hD hE hJ)
    · exact orderedChartFiberCanonicalAllocationRange_pairwise_disjoint K hn hm h F G hC a b ha hb hab D E J hD hE hJ
    · exact orderedChartFiberCanonicalAllocationRange_cover K hn hm h F G hC a b ha hb hab D E J hD hE hJ
    · exact orderedChartFiberCanonicalAllocationRange_relabel K hn hm h F G hC a b ha hb hab D E J hD hE hJ
  · apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := orderedChartTautologicalQuotient_surjective K J h x
    exact (DFunLike.congr_fun hτ.1 y).trans (DFunLike.congr_fun hτ₀ y).symm

/-- Flatness of the actual ordered projection and its punctual Gorenstein
socle condition imply the perfect determinant pairing on every Ferrers chart. -/
theorem reducedOrderedChart_existsUnique_perfect_alternate_of_flat_of_socle
    {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n) [Flat (isospectralToHilbert K hn)]
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃! a : reducedOrderedChartRing K D →ₗ[CoordinateRing K (ferrersWords D)] CoordinateRing K (ferrersWords D),
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D ∧
        Function.Bijective (splittingProductPairing a) :=
  reducedOrderedChart_existsUnique_perfect_alternate_of_isospectralToHilbert_flat K D hn hSocle
    (orderedAlternationDisjointTransfer_proved K)

/-- The perfect pairing persists under arbitrary scalar extension of the
Ferrers chart algebra under the same flatness and socle conditions. -/
theorem reducedOrderedChart_existsUnique_perfect_alternate_baseChange_of_flat_of_socle
    {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n) [Flat (isospectralToHilbert K hn)]
    (hSocle : punctualOrderedFiberSocleOne K)
    (T : Type*) [CommRing T] [Algebra (CoordinateRing K (ferrersWords D)) T] :
    ∃! a : reducedOrderedChartRing K D →ₗ[CoordinateRing K (ferrersWords D)] CoordinateRing K (ferrersWords D),
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D ∧
        Function.Bijective (splittingProductPairing (Module.Dual.baseChange T a)) :=
  reducedOrderedChart_existsUnique_perfect_alternate_baseChange_of_isospectralToHilbert_flat K D hn hSocle
    (orderedAlternationDisjointTransfer_proved K) T

end QtSelection.Geometry.Character
