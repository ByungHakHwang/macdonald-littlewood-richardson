import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberRelabel
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartRingEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Scaling
import QtSelection.Geometry.MonomialChart.Representable.Scaling

/-!
# Coordinate scaling on a fixed isospectral chart fibre
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D

local instance : IsReduced (reducedOrderedChartRing S D) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

/-- Scaling of the chart point and scaling of the ordered points induce the
same transformation on the cycle coefficients. -/
theorem chartScale_comp_cycleCoefficientHom (a b : Sˣ) :
    (chartScale S (ferrersWords D) a b).comp (cycleCoefficientHom S n (ferrersWords D)) =
      (cycleCoefficientHom S n (ferrersWords D)).comp (cycleScale (a : S) (b : S) n) := by
  rw [eval_cycleCoefficientHom, ← AlgHom.id_comp (chartScale S (ferrersWords D) a b),
    pointOfHom_comp_chartScale, MatrixPoint.rescaleChart_cycleForm]
  apply MvPolynomial.algHom_ext
  intro i
  rw [aeval_X, AlgHom.comp_apply, cycleScale_X, map_smul, cycleCoefficient_form_smul_coordinates]
  have hWeight : cycleIndexWeight
      (↑(Units.map (algebraMap S Chart).toMonoidHom a) : Chart)
      (↑(Units.map (algebraMap S Chart).toMonoidHom b) : Chart) i =
        algebraMap S Chart (cycleIndexWeight (a : S) (b : S) i) :=
    cycleIndexWeight_map (algebraMap S Chart) (a : S) (b : S) i
  have hCoeff : cycleCoefficient i (CycleForm.form (pointOfHom (AlgHom.id S Chart)).x
      (pointOfHom (AlgHom.id S Chart)).y) = cycleCoefficientHom S n (ferrersWords D) (X i) := by
    rw [cycleCoefficientHom, aeval_X]
    rfl
  calc
    _ = cycleCoefficientHom S n (ferrersWords D) (X i) *
        algebraMap S Chart (cycleIndexWeight (a : S) (b : S) i) := congrArg₂ (· * ·) hCoeff hWeight
    _ = _ := (mul_comm _ _).trans (Algebra.smul_def (R := S) (A := Chart) _ _).symm

private def scaledChartInput (a b : Sˣ) : Chart →+* Reduced :=
  (algebraMap Chart Reduced).comp (chartScale S (ferrersWords D) a b).toRingHom

private def scaledOrderedInput (a b : Sˣ) : OrderedCoordinateRing S n →+* Reduced :=
  (orderedProjectionRingHom S D).comp (orderedScale (a : S) (b : S) n).toRingHom

private theorem scaledInput_compatible (a b : Sˣ) :
    (scaledChartInput S D a b).comp (cycleCoefficientHom S n (ferrersWords D)).toRingHom =
      (scaledOrderedInput S D a b).comp (orderedCycleCoefficientHom S n).toRingHom := by
  apply RingHom.ext
  intro p
  change algebraMap Chart Reduced ((chartScale S (ferrersWords D) a b) (cycleCoefficientHom S n _ p)) =
    orderedProjectionRingHom S D ((orderedScale (a : S) (b : S) n) (orderedCycleCoefficientHom S n p))
  rw [← AlgHom.comp_apply, chartScale_comp_cycleCoefficientHom, ← AlgHom.comp_apply,
    orderedScale_comp_cycleCoefficientHom, AlgHom.comp_apply, AlgHom.comp_apply]
  exact congrArg (Ideal.Quotient.mk (nilradical (orderedChartRing S D)))
    (orderedChartCoefficient_relation S D _)

/-- Scaling the two coordinates acts on the reduced ordered chart. -/
def reducedOrderedChartScale (a b : Sˣ) : Reduced →+* Reduced :=
  reducedOrderedChartRingLift S D (scaledChartInput S D a b) (scaledOrderedInput S D a b)
    (scaledInput_compatible S D a b)

theorem reducedOrderedChartScale_chart (a b : Sˣ) (c : Chart) :
    reducedOrderedChartScale S D a b (algebraMap Chart Reduced c) =
      algebraMap Chart Reduced (chartScale S (ferrersWords D) a b c) := by
  change reducedOrderedChartRingLift S D _ _ (scaledInput_compatible S D a b)
    (Ideal.Quotient.mk _ (orderedChartInputHom S D c)) = _
  rw [reducedOrderedChartRingLift_mk]
  exact DFunLike.congr_fun (orderedChartRingLift_comp_input S D _ _ (scaledInput_compatible S D a b)) c

theorem reducedOrderedChartScale_ordered (a b : Sˣ) (p : OrderedCoordinateRing S n) :
    reducedOrderedChartScale S D a b (orderedProjectionRingHom S D p) =
      orderedProjectionRingHom S D (orderedScale (a : S) (b : S) n p) := by
  change reducedOrderedChartRingLift S D _ _ (scaledInput_compatible S D a b)
    (Ideal.Quotient.mk _ (orderedChartPointHom S D p)) = _
  rw [reducedOrderedChartRingLift_mk]
  exact DFunLike.congr_fun (orderedChartRingLift_comp_points S D _ _ (scaledInput_compatible S D a b)) p

variable (R : Type u) [CommRing R] [Algebra (CoordinateRing S (ferrersWords D)) R]

local notation "Fiber" => orderedChartFiberRing S D R
local notation "includeReduced" =>
  (Algebra.TensorProduct.includeRight (R := Chart) : Reduced →ₐ[Chart] Fiber)

/-- Compatibility of a chart base point with a given rescaling. -/
def ChartScaleFixed (a b : Sˣ) : Prop :=
  (algebraMap Chart R).comp (chartScale S (ferrersWords D) a b).toRingHom = algebraMap Chart R

/-- Scaling induces an algebra endomorphism on a fixed chart fibre. -/
def orderedChartFiberScale (a b : Sˣ) (h : ChartScaleFixed S D R a b) : Fiber →ₐ[R] Fiber := by
  let f : Reduced →ₐ[Chart] Fiber :=
    { __ := (includeReduced).toRingHom.comp (reducedOrderedChartScale S D a b)
      commutes' c := by
        change includeReduced (reducedOrderedChartScale S D a b (algebraMap Chart Reduced c)) = _
        rw [reducedOrderedChartScale_chart, AlgHom.commutes, IsScalarTower.algebraMap_apply Chart R Fiber,
          IsScalarTower.algebraMap_apply Chart R Fiber]
        exact congrArg (algebraMap R Fiber) (DFunLike.congr_fun h c) }
  exact AlgHom.liftEquiv Chart R Reduced Fiber f

omit [Algebra (CoordinateRing S (ferrersWords D)) R] in
private theorem pencilWeights_algebraMap [Algebra S R] (a b : S) (j : Bool) :
    algebraMap S R (CycleForm.pencilWeights a b j) =
      CycleForm.pencilWeights (algebraMap S R a) (algebraMap S R b) j := by
  cases j <;> rfl

theorem orderedChartFiberScale_projection (a b : Sˣ) (h : ChartScaleFixed S D R a b)
    (p : OrderedCoordinateRing S n) :
    orderedChartFiberScale S D R a b h (orderedChartFiberProjectionRingHom S D R p) =
      orderedChartFiberProjectionRingHom S D R (orderedScale (a : S) (b : S) n p) := by
  change orderedChartFiberScale S D R a b h (1 ⊗ₜ[Chart] orderedProjectionRingHom S D p) = _
  unfold orderedChartFiberScale
  rw [AlgHom.liftEquiv_tmul, one_smul]
  change includeReduced (reducedOrderedChartScale S D a b (orderedProjectionRingHom S D p)) = _
  rw [reducedOrderedChartScale_ordered]
  rfl

variable [Algebra S R] [IsScalarTower S (CoordinateRing S (ferrersWords D)) R]

@[simp]
theorem orderedChartFiberScale_coordinate (a b : Sˣ) (h : ChartScaleFixed S D R a b)
    (i : OrderedLabel.{u} n × Bool) :
    orderedChartFiberScale S D R a b h (orderedChartFiberCoordinate S D R i) =
      CycleForm.pencilWeights (algebraMap S R (a : S)) (algebraMap S R (b : S)) i.2 •
        orderedChartFiberCoordinate S D R i := by
  rw [← orderedChartFiberProjectionRingHom_X, orderedChartFiberScale_projection, orderedScale_X,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, orderedChartFiberProjectionRingHom_C,
    orderedChartFiberProjectionRingHom_X, ← Algebra.smul_def, pencilWeights_algebraMap]

/-- Evaluation at fibre coordinates intertwines both scaling actions. -/
theorem orderedChartFiberScale_comp_eval (a b : Sˣ) (h : ChartScaleFixed S D R a b) :
    (orderedChartFiberScale S D R a b h).comp (orderedChartFiberEval S D R) =
      (orderedChartFiberEval S D R).comp
        (orderedScale (algebraMap S R (a : S)) (algebraMap S R (b : S)) n) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, orderedScale_X, map_smul, orderedChartFiberEval, aeval_X]
  exact orderedChartFiberScale_coordinate S D R a b h i

omit [Algebra S R] [IsScalarTower S Chart R] in
theorem orderedChartFiberAlgHom_ext {f g : Fiber →ₐ[R] Fiber}
    (h : ∀ i, f (orderedChartFiberCoordinate S D R i) = g (orderedChartFiberCoordinate S D R i)) : f = g := by
  have he : f.comp (orderedChartFiberEval S D R) = g.comp (orderedChartFiberEval S D R) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, orderedChartFiberEval, aeval_X] using h i
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := orderedChartFiberEval_surjective S D R a
  exact DFunLike.congr_fun he p

@[simp]
theorem orderedChartFiberScale_one (h : ChartScaleFixed S D R 1 1) :
    orderedChartFiberScale S D R 1 1 h = AlgHom.id R Fiber := by
  apply orderedChartFiberAlgHom_ext S D R
  rintro ⟨i, j⟩
  cases j <;> simp

theorem orderedChartFiberScale_mul (a b c d : Sˣ) (ha : ChartScaleFixed S D R a b)
    (hc : ChartScaleFixed S D R c d) (h : ChartScaleFixed S D R (a * c) (b * d)) :
    orderedChartFiberScale S D R (a * c) (b * d) h =
      (orderedChartFiberScale S D R a b ha).comp (orderedChartFiberScale S D R c d hc) := by
  apply orderedChartFiberAlgHom_ext S D R
  rintro ⟨i, j⟩
  simp only [AlgHom.comp_apply, orderedChartFiberScale_coordinate, map_smul, smul_smul]
  cases j <;> simp [mul_comm]

theorem orderedChartFiberScale_comm_relabel (a b : Sˣ) (h : ChartScaleFixed S D R a b)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (orderedChartFiberScale S D R a b h).comp (orderedChartFiberRelabel S D R σ) =
      (orderedChartFiberRelabel S D R σ).comp (orderedChartFiberScale S D R a b h) := by
  apply orderedChartFiberAlgHom_ext S D R
  intro i
  simp only [AlgHom.comp_apply, orderedChartFiberRelabel_coordinate, orderedChartFiberScale_coordinate, map_smul]

/-- The two scaling parameters act linearly on every fibre over a point
fixed by the whole two-dimensional torus. -/
def orderedChartFiberTorusRepresentation (h : ∀ a b, ChartScaleFixed S D R a b) :
    Representation R (Sˣ × Sˣ) Fiber where
  toFun p := (orderedChartFiberScale S D R p.1 p.2 (h p.1 p.2)).toLinearMap
  map_one' := by
    change (orderedChartFiberScale S D R 1 1 (h 1 1)).toLinearMap = _
    rw [orderedChartFiberScale_one]
    rfl
  map_mul' p q := by
    change (orderedChartFiberScale S D R (p.1 * q.1) (p.2 * q.2) (h _ _)).toLinearMap = _
    rw [orderedChartFiberScale_mul S D R p.1 p.2 q.1 q.2 (h _ _) (h _ _)]
    rfl

end QtSelection.Geometry.MonomialChart.Atlas
