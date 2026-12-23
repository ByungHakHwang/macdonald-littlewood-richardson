import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ReducedChart
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalQuotient

/-!
# Fibres of the isospectral projection on a Ferrers chart
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart MvPolynomial

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)
variable (R : Type u) [CommRing R] [Algebra (CoordinateRing S (ferrersWords D)) R]

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "ReducedRing" => reducedOrderedChartRing S D

/-- The coordinate ring after base change of the reduced ordered Ferrers chart. -/
abbrev orderedChartFiberRing := R ⊗[ChartRing] ReducedRing

local notation "FiberRing" => orderedChartFiberRing S D R
local notation "toChart" => Spec.algebraMap ChartRing R
local notation "includeReduced" =>
  (Algebra.TensorProduct.includeRight (R := ChartRing) : ReducedRing →ₐ[ChartRing] FiberRing)

/-- Base changing a reduced ordered chart still gives a finite algebra. -/
theorem orderedChartFiberRing_finite (hn : 0 < n) : Module.Finite R FiberRing := by
  let : Module.Finite ChartRing ReducedRing := reducedOrderedChartRing_finite S D hn
  infer_instance

/-- The coefficient ring computes the actual fibre of the isospectral morphism. -/
def isospectralChartFiberIso [Algebra ℚ S] (hn : 0 < n) :
    pullback (toChart ≫ ferrersChartInclusion S hn D) (isospectralToHilbert S hn) ≅
      Spec (CommRingCat.of FiberRing) := by
  let h := (IsPullback.of_hasPullback toChart (reducedOrderedChartToChart S D)).flip.paste_horiz
    (isospectralChartInclusion_isPullback S hn D)
  refine h.flip.isoPullback.symm ≪≫ ?_
  rw [reducedOrderedChartToChart_eq]
  exact pullbackSpecIso ChartRing R ReducedRing

/-- The ordered variables retain their labels in the base-changed chart algebra. -/
def orderedChartFiberCoordinate (v : OrderedLabel.{u} n × Bool) : FiberRing :=
  includeReduced (Ideal.Quotient.mk _ (orderedChartPointHom S D (X v)))

/-- Evaluation at the coordinates of the ordered labels in the fibre. -/
def orderedChartFiberEval :
    MvPolynomial (OrderedLabel.{u} n × Bool) R →ₐ[R] FiberRing :=
  aeval (orderedChartFiberCoordinate S D R)

private theorem orderedChartFiberEval_map (p : MvPolynomial (OrderedLabel.{u} n × Bool) ChartRing) :
    orderedChartFiberEval S D R (MvPolynomial.map (algebraMap ChartRing R) p) =
      includeReduced (Ideal.Quotient.mk _ (orderedChartPolynomialEval S D p)) := by
  suffices h : (orderedChartFiberEval S D R).toRingHom.comp
      (MvPolynomial.map (algebraMap ChartRing R)) = (includeReduced).toRingHom.comp
        ((Ideal.Quotient.mk _).comp (orderedChartPolynomialEval S D)) from
    DFunLike.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      orderedChartFiberEval, aeval_C, orderedChartPolynomialEval, eval₂Hom_C]
    exact (Algebra.TensorProduct.algebraMap_apply' a)
  · intro v
    simp [orderedChartFiberEval, orderedChartFiberCoordinate, orderedChartPolynomialEval]

/-- The labelled coordinates generate the fibre algebra after arbitrary affine base change. -/
theorem orderedChartFiberEval_surjective : Function.Surjective (orderedChartFiberEval S D R) := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨p, rfl⟩ := orderedChartPolynomialEval_surjective S D b
    refine ⟨C a * MvPolynomial.map (algebraMap ChartRing R) p, ?_⟩
    rw [map_mul, orderedChartFiberEval_map]
    simp only [orderedChartFiberEval, aeval_C]
    change (a ⊗ₜ[ChartRing] (1 : ReducedRing)) * ((1 : R) ⊗ₜ[ChartRing] _) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add a b ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact ⟨p + q, map_add _ _ _⟩

/-- Study one label in the base-changed algebra. -/
def orderedChartFiberLabelEval (i : OrderedLabel.{u} n) : Plane (R := R) →ₐ[R] FiberRing :=
  aeval (fun | PlaneVar.x => orderedChartFiberCoordinate S D R (i, false)
              | PlaneVar.y => orderedChartFiberCoordinate S D R (i, true))

private theorem orderedChartFiberLabelEval_comp_map (i : OrderedLabel.{u} n) :
    (orderedChartFiberLabelEval S D R i).toRingHom.comp
      (MvPolynomial.map (algebraMap ChartRing R)) = (includeReduced).toRingHom.comp
        ((Ideal.Quotient.mk _).comp (orderedChartLabelEval S D i)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      orderedChartFiberLabelEval, aeval_C, orderedChartLabelEval, eval₂Hom_C]
    exact (Algebra.TensorProduct.algebraMap_apply' a)
  · intro v
    cases v <;> simp [orderedChartFiberLabelEval, orderedChartFiberCoordinate, orderedChartLabelEval]

/-- Every equation of the specialised plane family still vanishes at each label. -/
theorem orderedChartFiberLabelEval_zero_of_mem [Algebra S R] [IsScalarTower S ChartRing R]
    (hn : 0 < n) (i : OrderedLabel.{u} n) {q : Plane (R := R)}
    (hq : q ∈ (homEquivChartIdeal (IsScalarTower.toAlgHom S ChartRing R)).val) :
    orderedChartFiberLabelEval S D R i q = 0 := by
  obtain ⟨j, hj⟩ := ferrersWords_hasOne hn D
  have hIdeal : (homEquivChartIdeal (IsScalarTower.toAlgHom S ChartRing R)).val =
      (orderedChartTautologicalIdeal S D).map (MvPolynomial.map (algebraMap ChartRing R)) := by
    simpa using homEquivChartIdeal_comp (IsScalarTower.toAlgHom S ChartRing R)
      (AlgHom.id S ChartRing) hj
  have hKer : (homEquivChartIdeal (IsScalarTower.toAlgHom S ChartRing R)).val ≤
      RingHom.ker (orderedChartFiberLabelEval S D R i).toRingHom := by
    rw [hIdeal, Ideal.map_le_iff_le_comap]
    intro p hp
    change ((orderedChartFiberLabelEval S D R i).toRingHom.comp
      (MvPolynomial.map (algebraMap ChartRing R))) p = 0
    rw [orderedChartFiberLabelEval_comp_map]
    change includeReduced (Ideal.Quotient.mk _ (orderedChartLabelEval S D i p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (orderedChartLabelEval_mem_nilradical S D hn i hp),
      map_zero]
  exact hKer hq

end QtSelection.Geometry.MonomialChart.Atlas
