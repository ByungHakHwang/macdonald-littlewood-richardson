import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualOpenCover

/-!
# The overlap of two standard residual-socle charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

universe u

variable {K : Type u} [Field K] {n : ℕ}
variable (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (b : Module.Basis ι K (residualPointSocle G c))

/-- Standard homogeneous coordinates written with the distinguished
coordinate normalized to one. -/
def fixedResidualChartCoordinates (j : ι) : ι → MvPolynomial {k : ι // k ≠ j} K :=
  ((normalizedVectorEquiv _ j).symm fun k ↦ MvPolynomial.X k).val

omit [Fintype ι] [DecidableEq ι] in
private theorem lineCoordinateIdeal_span {R : Type u} [CommRing R] (v : ι → R) (i : ι) :
    lineCoordinateIdeal (Submodule.span R {v}) i = Ideal.span {v i} := by
  change LinearMap.range (lineCoordinate (Submodule.span R {v}) i) = Submodule.span R {v i}
  rw [lineCoordinate, LinearMap.range_comp, Submodule.range_subtype,
    Submodule.map_span, Set.image_singleton]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem lineCoordinateOpen_span {R : Type u} [CommRing R] (v : ι → R) (i : ι) :
    lineCoordinateOpen (Submodule.span R {v}) i = PrimeSpectrum.basicOpen (v i) := by
  ext p
  change PrimeSpectrum R at p
  change p ∈ lineCoordinateOpen (Submodule.span R {v}) i ↔
    p ∈ PrimeSpectrum.basicOpen (v i)
  rw [mem_lineCoordinateOpen_iff, lineCoordinateIdeal_span, Ideal.span_le, Set.singleton_subset_iff]
  rfl

section Comparison

variable (i j : ι)

local notation "A" => MvPolynomial {k : ι // k ≠ j} K
local notation "a" => fixedNestedResidualFiberChartMap G c b j
local notation "f" => fixedNestedResidualFiberChartMap G c b i
local notation "ha" => fixedNestedResidualFiberChartMap_overBase G c b j
local notation "W" => fixedNestedResidualFiberCoordinateLine G c b a ha
local notation "v" => fixedResidualChartCoordinates (K := K) j

private theorem fixedResidualChartCoordinateLine_eq_span :
    (W).line = Submodule.span A {v} := by
  let r := fixedResidualSocleCoordinates G c b A
  rw [fixedNestedResidualFiberCoordinateLine_line]
  have h :
      (fixedNestedResidualFiber_affinePointEquivSubline G c A ⟨a, ha⟩).line =
        Submodule.span A {r v} :=
    fixedNestedResidualFiberChartPointEquiv_symm_line G c b A j (AlgHom.id K A)
  rw [h, ← Set.image_singleton, ← Submodule.map_span,
    Submodule.comap_map_eq_of_injective (fixedResidualSocleCoordinates_injective G c b A)]

private theorem fixedResidualChartOverlapOpen :
    lineCoordinateOpen (W).line i = PrimeSpectrum.basicOpen (v i) := by
  rw [fixedResidualChartCoordinateLine_eq_span G c b j, lineCoordinateOpen_span]

/-- The intersection of the (i)th and (j)th standard affine charts is
the localization of the (j)th chart at the (i)th normalized coordinate. -/
def fixedResidualChartOverlapIso :
    pullback f a ≅ Spec (CommRingCat.of (Localization.Away (v i))) :=
  (fixedResidualChart_pullback_iso G c b a ha i).val ≪≫
    (Spec (CommRingCat.of A)).isoOfEq (fixedResidualChartOverlapOpen G c b i j) ≪≫
    basicOpenIsoSpecAway (R := CommRingCat.of A) (v i)

/-- The projection of the overlap into the (j)th chart is the localization morphism. -/
theorem fixedResidualChartOverlapIso_hom_comp :
    (fixedResidualChartOverlapIso G c b i j).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (v i)))) = pullback.snd f a := by
  unfold fixedResidualChartOverlapIso
  simp only [Iso.trans_hom, Category.assoc]
  have hLocal := basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A) (v i)
  change (basicOpenIsoSpecAway (R := CommRingCat.of A) (v i)).hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (v i)))) =
      Scheme.Opens.ι (X := Spec (CommRingCat.of A)) (PrimeSpectrum.basicOpen (v i)) at hLocal
  have hEq := Scheme.isoOfEq_hom_ι (Spec (CommRingCat.of A))
    (fixedResidualChartOverlapOpen G c b i j)
  rw [hLocal, hEq]
  exact (fixedResidualChart_pullback_iso G c b a ha i).property

end Comparison

end QtSelection.Geometry.MonomialChart.Atlas
