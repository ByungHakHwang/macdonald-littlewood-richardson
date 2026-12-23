import QtSelection.Geometry.DeterminantLaw.TraceDiscriminantReduced
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalReducedFibres

/-!
# The trace discriminant open on a Ferrers chart

Inverting the universal trace discriminant makes the tautological algebra
reduced over a reduced base. Its geometric fibres have distinct points, so
this principal open lies in the image of the distinct ordered locus.
-/

universe u

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open DeterminantLaw MvPolynomial QuadraticChart Representable

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "TautIdeal" => orderedChartTautologicalIdeal S D
local notation "TautRing" => Plane (R := ChartRing) ⧸ TautIdeal
local notation "ReducedRing" => reducedOrderedChartRing S D

/-- The discriminant of the trace pairing in the universal Ferrers basis. -/
def orderedChartTautologicalDiscriminant : ChartRing :=
  Algebra.discr ChartRing (orderedChartTautologicalBasis S D)

/-- The universal tautological algebra on the trace discriminant open of a reduced chart
is reduced. -/
theorem orderedChartTautological_isReduced_on_discriminant [IsReduced ChartRing] :
    IsReduced (Localization.Away (orderedChartTautologicalDiscriminant S D) ⊗[ChartRing] TautRing) :=
  isReduced_localization_discr_tensor (orderedChartTautologicalBasis S D)

/-- A dense trace discriminant open of a reduced Ferrers chart gives a reduced universal
finite free tautological algebra. -/
theorem orderedChartTautological_isReduced_of_dense_discriminant [IsReduced ChartRing]
    (hd : Dense (PrimeSpectrum.basicOpen (orderedChartTautologicalDiscriminant S D) :
      Set (PrimeSpectrum ChartRing))) : IsReduced TautRing := by
  have : IsReduced (Localization.Away (orderedChartTautologicalDiscriminant S D) ⊗[ChartRing] TautRing) :=
    orderedChartTautological_isReduced_on_discriminant S D
  exact isReduced_of_tensorLocalizationAway_dense_basicOpen (orderedChartTautologicalBasis S D) hd

private theorem discriminant_geometricResidue_ne_zero (p : PrimeSpectrum ChartRing)
    (hp : p ∈ PrimeSpectrum.basicOpen (orderedChartTautologicalDiscriminant S D)) :
    geometricResidueMap p (orderedChartTautologicalDiscriminant S D) ≠ 0 := by
  intro hz
  have hnon := (PrimeSpectrum.mem_basicOpen (orderedChartTautologicalDiscriminant S D) p).mp hp
  apply hnon
  rw [← Ideal.ker_algebraMap_residueField (R := ChartRing) p.asIdeal, RingHom.mem_ker]
  apply (algebraMap p.asIdeal.ResidueField (AlgebraicClosure p.asIdeal.ResidueField)).injective
  exact hz.trans (map_zero _).symm

private def geometricTautologicalBaseChange (hn : 0 < n) (p : PrimeSpectrum ChartRing) :
    let K := AlgebraicClosure p.asIdeal.ResidueField
    let : Algebra ChartRing K := (geometricResidueMap p).toAlgebra
    (K ⊗[ChartRing] TautRing) ≃ₐ[K] orderedChartGeometricTautologicalRing S D p := by
  let K := AlgebraicClosure p.asIdeal.ResidueField
  letI : Algebra S K := ((geometricResidueMap p).comp (algebraMap S ChartRing)).toAlgebra
  letI : Algebra ChartRing K := (geometricResidueMap p).toAlgebra
  let f : ChartRing →ₐ[S] K := chartGeometricResidueHom S D p
  have hj := Classical.choose_spec (ferrersWords_hasOne hn D)
  have hI : (homEquivChartIdeal f).val = (TautIdeal).map (MvPolynomial.map (algebraMap ChartRing K)) := by
    change (homEquivChartIdeal f).val = (TautIdeal).map (MvPolynomial.map f.toRingHom)
    simpa only [AlgHom.comp_id] using homEquivChartIdeal_comp f (AlgHom.id S ChartRing) hj
  exact (AffineFamily.quotientBaseChangeEquiv (S := K) TautIdeal).trans (Ideal.quotientEquivAlgOfEq K hI.symm)

private theorem reducedTensor_of_discr_map_ne_zero {R A K ι : Type*} [CommRing R] [CommRing A]
    [Field K] [Algebra R A] [Algebra R K] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (h : algebraMap R K (Algebra.discr R b) ≠ 0) :
    IsReduced (K ⊗[R] A) :=
  isReduced_of_isUnit_discr (b.baseChange K)
    ((congrArg (fun x : K ↦ IsUnit x) (discr_baseChange b K)).mpr (isUnit_iff_ne_zero.mpr h))

private theorem reducedTensorGeometric_of_discriminant (p : PrimeSpectrum ChartRing)
    (hp : p ∈ PrimeSpectrum.basicOpen (orderedChartTautologicalDiscriminant S D)) :
    let K := AlgebraicClosure p.asIdeal.ResidueField
    let : Algebra ChartRing K := (geometricResidueMap p).toAlgebra
    IsReduced (K ⊗[ChartRing] TautRing) := by
  let K := AlgebraicClosure p.asIdeal.ResidueField
  let : Algebra ChartRing K := (geometricResidueMap p).toAlgebra
  exact reducedTensor_of_discr_map_ne_zero (K := K) (orderedChartTautologicalBasis S D)
    (discriminant_geometricResidue_ne_zero S D p hp)

/-- Every geometric tautological fibre over the trace discriminant open is reduced. -/
theorem orderedChartTautologicalDiscriminant_basicOpen_subset_geometricallyReduced (hn : 0 < n) :
    (PrimeSpectrum.basicOpen (orderedChartTautologicalDiscriminant S D) : Set (PrimeSpectrum ChartRing)) ⊆
      orderedChartGeometricallyReducedLocus S D := by
  intro p hp
  let e := geometricTautologicalBaseChange S D hn p
  have := reducedTensorGeometric_of_discriminant S D p hp
  exact isReduced_of_injective e.symm e.symm.injective

/-- The trace discriminant principal open lies in the image of the ordered distinct open. -/
theorem orderedChartTautologicalDiscriminant_basicOpen_subset_vandermonde_image (hn : 0 < n) :
    (PrimeSpectrum.basicOpen (orderedChartTautologicalDiscriminant S D) : Set (PrimeSpectrum ChartRing)) ⊆
      PrimeSpectrum.comap (algebraMap ChartRing ReducedRing) ''
        (PrimeSpectrum.basicOpen (reducedOrderedChartVandermonde S D hn) : Set (PrimeSpectrum ReducedRing)) :=
  fun p hp ↦ mem_reducedOrderedChartVandermonde_image_of_reduced_geometricQuotient S D hn p
    (orderedChartTautologicalDiscriminant_basicOpen_subset_geometricallyReduced S D hn hp)

end QtSelection.Geometry.MonomialChart.Atlas
