import QtSelection.Geometry.Column.CurvilinearChart
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalIntegral
import QtSelection.Geometry.MonomialChart.Atlas.PlaneIntegral
import QtSelection.Geometry.Punctual.GenericDimension
import QtSelection.Geometry.Punctual.OpenCoverDimension

/-!
# Krull dimension of the plane Hilbert scheme
-/

open AlgebraicGeometry Topology Set

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Column Punctual

private theorem affine_dimension_le_nonempty_open {K R : Type u} [Field K] [CommRing R]
    [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] {X : Type u} [TopologicalSpace X]
    [IrreducibleSpace X] (f : PrimeSpectrum R → X) (hf : IsOpenEmbedding f)
    (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) :
    topologicalKrullDim (PrimeSpectrum R) ≤ topologicalKrullDim U := by
  have hRange : (Set.range f).Nonempty := Set.range_nonempty f
  obtain ⟨_, hfx, p, rfl⟩ := nonempty_preirreducible_inter hU hf.isOpen_range hne hRange
  obtain ⟨_, ⟨a, rfl⟩, ha, hInc⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    (hU.preimage hf.continuous) p hfx
  have ha₀ : a ≠ 0 := fun h ↦ (PrimeSpectrum.mem_basicOpen a p).mp ha (h ▸ p.asIdeal.zero_mem)
  let L := Localization.Away a
  let g := PrimeSpectrum.comap (algebraMap R L)
  have hg : IsOpenEmbedding g := PrimeSpectrum.localization_away_isOpenEmbedding L a
  have hgu (x : PrimeSpectrum L) : f (g x) ∈ U := by
    apply hInc
    change g x ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R))
    rw [← PrimeSpectrum.localization_away_comap_range L a]
    exact ⟨x, rfl⟩
  let e (x : PrimeSpectrum L) : U := ⟨f (g x), hgu x⟩
  have he : IsInducing e := IsInducing.subtypeVal.of_comp_iff.mp (hf.isInducing.comp hg.isInducing)
  have hDim : topologicalKrullDim (PrimeSpectrum L) = topologicalKrullDim (PrimeSpectrum R) := by
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_away_eq_of_ne_zero K R ha₀]
  rw [← hDim]
  exact he.topologicalKrullDim_le

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- The actual plane Hilbert scheme has Krull dimension twice its length. -/
theorem topologicalKrullDim_ferrersScheme_eq {n : ℕ} (hn : 0 < n) :
    topologicalKrullDim (ferrersScheme K hn) = ((2 * n : ℕ) : WithBot ℕ∞) := by
  let C : FerrersIndex.{u} n := curvilinearColumnIndex n
  let B := CoordinateRing K (ferrersWords C)
  let f := ferrersChartInclusion K hn C
  have hB : topologicalKrullDim (PrimeSpectrum B) = ((2 * n : ℕ) : WithBot ℕ∞) := by
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      ringKrullDim_eq_of_ringEquiv (curvilinearColumnChartRingEquiv K hn).toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp [two_mul]
  let hDomainB : IsDomain B := ferrersChart_isDomain_of_isIntegral K C hn
  let U : Set (ferrersScheme K hn) := Set.range f
  have hU : IsOpen U := f.isOpenEmbedding.isOpen_range
  have hUne : U.Nonempty := ⟨f (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B), _, rfl⟩
  have hDimU : topologicalKrullDim U = topologicalKrullDim (PrimeSpectrum B) :=
    (f.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _).symm
  apply le_antisymm ?_ (hB ▸ f.isOpenEmbedding.isInducing.topologicalKrullDim_le)
  rw [topologicalKrullDim_eq_iSup_of_openCover
    (fun D : FerrersIndex.{u} n ↦ (ferrersChartInclusion K hn D).base)
    (fun D ↦ (ferrersChartInclusion K hn D).isOpenEmbedding)
    (chartInGlued_jointly_surjective K ferrersWords (ferrersWords_hasOne hn))]
  refine iSup_le fun D ↦ ?_
  let R := CoordinateRing K (ferrersWords D)
  let hDomainR : IsDomain R := ferrersChart_isDomain_of_isIntegral K D hn
  let j : PrimeSpectrum R → ferrersScheme K hn := ferrersChartInclusion K hn D
  exact (affine_dimension_le_nonempty_open (K := K) j
    (ferrersChartInclusion K hn D).isOpenEmbedding U hU hUne).trans_eq (hDimU.trans hB)

/-- The dimension formula includes the Hilbert scheme of length zero. -/
theorem topologicalKrullDim_hilbertScheme_eq (n : ℕ) :
    topologicalKrullDim (hilbertScheme K n) = ((2 * n : ℕ) : WithBot ℕ∞) := by
  cases n with
  | zero =>
    change topologicalKrullDim (PrimeSpectrum K) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
    norm_num
  | succ n => exact topologicalKrullDim_ferrersScheme_eq K (Nat.succ_pos n)

/-- Each nonempty Ferrers chart has the full Hilbert-scheme dimension. -/
theorem ringKrullDim_ferrersChart_eq {n : ℕ} (hn : 0 < n) (D : FerrersIndex.{u} n) :
    ringKrullDim (CoordinateRing K (ferrersWords D)) = ((2 * n : ℕ) : WithBot ℕ∞) := by
  let R := CoordinateRing K (ferrersWords D)
  let : IsDomain R := ferrersChart_isDomain_of_isIntegral K D hn
  let j := ferrersChartInclusion K hn D
  let U : Set (ferrersScheme K hn) := Set.range j
  have hU : IsOpen U := j.isOpenEmbedding.isOpen_range
  have hUne : U.Nonempty := ⟨j (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R), _, rfl⟩
  have hDimU : topologicalKrullDim U = ringKrullDim R :=
    (j.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R)
  apply le_antisymm
  · rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← topologicalKrullDim_ferrersScheme_eq K hn]
    exact j.isOpenEmbedding.isInducing.topologicalKrullDim_le
  · let C : FerrersIndex.{u} n := curvilinearColumnIndex n
    let B := CoordinateRing K (ferrersWords C)
    let : IsDomain B := ferrersChart_isDomain_of_isIntegral K C hn
    let f := ferrersChartInclusion K hn C
    have hB : topologicalKrullDim (PrimeSpectrum B) = ((2 * n : ℕ) : WithBot ℕ∞) := by
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
        ringKrullDim_eq_of_ringEquiv (curvilinearColumnChartRingEquiv K hn).toRingEquiv,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp [two_mul]
    exact hB ▸ (affine_dimension_le_nonempty_open (K := K) f
      f.isOpenEmbedding U hU hUne).trans_eq hDimU

end QtSelection.Geometry.MonomialChart.Atlas
