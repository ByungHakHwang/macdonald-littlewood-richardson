import QtSelection.Geometry.DeterminantLaw.SplitDiscriminant
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalDiscriminantOpen

/-!
# The image of the distinct ordered open

The trace discriminant equals the square of the evaluation determinant at
any distinct field-valued lift. Thus the image of the distinct ordered open
is exactly the universal trace discriminant principal open.
-/

universe u

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open DeterminantLaw QuadraticChart Representable

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "TautIdeal" => orderedChartTautologicalIdeal S D
local notation "TautRing" => Plane (R := ChartRing) ⧸ TautIdeal
local notation "ReducedRing" => reducedOrderedChartRing S D

private theorem map_discr_eq_eval_det_sq_of_ne_zero {R A K ι : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [Field K] [Algebra R K]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (g : ι → A →ₐ[R] K)
    (h : (Matrix.of (fun i j ↦ g i (b j))).det ≠ 0) :
    algebraMap R K (Algebra.discr R b) = (Matrix.of (fun i j ↦ g i (b j))).det ^ 2 := by
  let gK (i : ι) : (K ⊗[R] A) →ₐ[K] K :=
    Algebra.TensorProduct.lift (AlgHom.id K K) (g i) (fun k a ↦ Commute.all k (g i a))
  have hM : Matrix.of (fun i j ↦ gK i ((b.baseChange K) j)) =
      Matrix.of (fun i j ↦ g i (b j)) := by
    ext i j
    change gK i ((b.baseChange K) j) = g i (b j)
    have heval : gK i ((1 : K) ⊗ₜ[R] b j) = g i (b j) :=
      (Algebra.TensorProduct.lift_tmul (AlgHom.id K K) (g i) (fun k a ↦ Commute.all k (g i a))
        (1 : K) (b j)).trans (one_mul _)
    exact (congrArg (gK i) (Module.Basis.baseChange_apply K b j)).trans heval
  have hunit : IsUnit (Matrix.of (fun i j ↦ gK i ((b.baseChange K) j))).det :=
    isUnit_iff_ne_zero.mpr (fun hz ↦ h ((congrArg Matrix.det hM).symm.trans hz))
  calc
    _ = Algebra.discr K (b.baseChange K) := (discr_baseChange b K).symm
    _ = _ := (discr_eq_eval_det_sq_of_isUnit (b.baseChange K) gK hunit).trans
      (congrArg (fun M : Matrix ι ι K ↦ M.det ^ 2) hM)

/-- At a field-valued point with distinct labels, the trace discriminant is the square
of the evaluation determinant. -/
theorem reducedOrderedChart_discriminant_eval_eq_vandermonde_sq_of_ne_zero (hn : 0 < n)
    {K : Type*} [Field K] [Algebra ChartRing K] (f : ReducedRing →ₐ[ChartRing] K)
    (hf : f (reducedOrderedChartVandermonde S D hn) ≠ 0) :
    algebraMap ChartRing K (orderedChartTautologicalDiscriminant S D) =
      f (reducedOrderedChartVandermonde S D hn) ^ 2 := by
  let b := orderedChartTautologicalBasis S D
  let g (i : OrderedLabel.{u} n) : TautRing →ₐ[ChartRing] K :=
    f.comp (reducedOrderedChartLabelMap S D hn i)
  let ef : labelledPlaneRing TautIdeal (OrderedLabel.{u} n) →ₐ[ChartRing] K :=
    f.comp (orderedChartTautologicalQuotientAlgHom S D hn)
  have hev : f (reducedOrderedChartVandermonde S D hn) = (Matrix.of (fun i j ↦ g i (b j))).det :=
    (AlgHom.map_det ef (labelledPlaneEvaluationMatrix TautIdeal b)).trans (congrArg Matrix.det rfl)
  exact (map_discr_eq_eval_det_sq_of_ne_zero b g (fun hz ↦ hf (hev.trans hz))).trans
    (congrArg (fun z : K ↦ z ^ 2) hev.symm)

/-- The image of the distinct-label principal open is exactly the principal open of the
tautological trace discriminant. -/
theorem reducedOrderedChartVandermonde_image_eq_discriminant_basicOpen (hn : 0 < n) :
    PrimeSpectrum.comap (algebraMap ChartRing ReducedRing) ''
      (PrimeSpectrum.basicOpen (reducedOrderedChartVandermonde S D hn) : Set (PrimeSpectrum ReducedRing)) =
        (PrimeSpectrum.basicOpen (orderedChartTautologicalDiscriminant S D) : Set (PrimeSpectrum ChartRing)) := by
  refine Set.Subset.antisymm ?_ (orderedChartTautologicalDiscriminant_basicOpen_subset_vandermonde_image S D hn)
  rintro _ ⟨p, hp, rfl⟩
  let K := p.asIdeal.ResidueField
  let : Algebra ChartRing K := ((algebraMap ReducedRing K).comp (algebraMap ChartRing ReducedRing)).toAlgebra
  let f : ReducedRing →ₐ[ChartRing] K := ⟨algebraMap ReducedRing K, fun _ ↦ rfl⟩
  have hV : f (reducedOrderedChartVandermonde S D hn) ≠ 0 := by
    intro hz
    have hmem : reducedOrderedChartVandermonde S D hn ∈ RingHom.ker (algebraMap ReducedRing K) := hz
    rw [Ideal.ker_algebraMap_residueField] at hmem
    exact (PrimeSpectrum.mem_basicOpen (reducedOrderedChartVandermonde S D hn) p).mp hp hmem
  have hd := reducedOrderedChart_discriminant_eval_eq_vandermonde_sq_of_ne_zero S D hn f hV
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  change algebraMap ChartRing ReducedRing (orderedChartTautologicalDiscriminant S D) ∉ p.asIdeal
  rw [← Ideal.ker_algebraMap_residueField (R := ReducedRing) p.asIdeal, RingHom.mem_ker]
  change algebraMap ChartRing K (orderedChartTautologicalDiscriminant S D) ≠ 0
  exact fun hz ↦ (pow_ne_zero 2 hV) (hd.symm.trans hz)

/-- On a reduced Ferrers base, the evaluation determinant is faithful exactly when the trace
discriminant open is dense. -/
theorem reducedOrderedChartVandermonde_faithful_iff_dense_discriminant [IsReduced ChartRing]
    (hn : 0 < n) :
    Function.Injective (fun r : ChartRing ↦ r • reducedOrderedChartVandermonde S D hn) ↔
      Dense (PrimeSpectrum.basicOpen (orderedChartTautologicalDiscriminant S D) : Set (PrimeSpectrum ChartRing)) := by
  rw [reducedOrderedChartVandermonde_faithful_iff_dense,
    reducedOrderedChartVandermonde_image_eq_discriminant_basicOpen]

end QtSelection.Geometry.MonomialChart.Atlas
