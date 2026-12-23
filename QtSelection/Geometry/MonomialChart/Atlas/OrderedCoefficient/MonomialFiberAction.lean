import QtSelection.Geometry.MonomialChart.Atlas.MonomialScaleFixed
import QtSelection.Geometry.MonomialChart.Atlas.ChartPoint
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberSchemeRelabel
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberScaling
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ScaleGrading

/-!
# The torus and label actions on the monomial isospectral fibre
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Replication MvPolynomial

universe u

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "D" => diagramFerrersIndex μ
local notation "Chart" => CoordinateRing K (ferrersWords D)

/-- The coefficient algebra of the rational monomial chart point. -/
abbrev monomialChartPointAlgebra : Algebra Chart K :=
  (monomialChartPoint K μ).toRingHom.toAlgebra

local instance : Algebra (CoordinateRing K (ferrersWords (diagramFerrersIndex μ))) K :=
  monomialChartPointAlgebra K μ

local instance : IsScalarTower K (CoordinateRing K (ferrersWords (diagramFerrersIndex μ))) K :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := Chart) (A := K) fun c ↦
    ((monomialChartPoint K μ).commutes c).symm

/-- The affine coordinate ring of the isospectral monomial fibre. -/
abbrev monomialIsospectralFiberRing := orderedChartFiberRing K D K

local notation "Fiber" => monomialIsospectralFiberRing K μ

theorem monomialIsospectralFiberRing_finite (h : 0 < μ.card) : Module.Finite K Fiber :=
  orderedChartFiberRing_finite K D K h

/-- The ordered label variables generate the monomial fibre algebra. -/
abbrev monomialIsospectralFiberEval : OrderedCoordinateRing K μ.card →ₐ[K] Fiber :=
  orderedChartFiberEval K D K

theorem monomialIsospectralFiberEval_surjective : Function.Surjective (monomialIsospectralFiberEval K μ) :=
  orderedChartFiberEval_surjective K D K

/-- The coordinate for a specified label and choice of axis. -/
abbrev monomialIsospectralFiberCoordinate (i : OrderedLabel.{u} μ.card × Bool) : Fiber :=
  orderedChartFiberCoordinate K D K i

/-- Algebra maps out of the fibre agree if they agree on the coordinates. -/
theorem monomialFiber_algHom_ext
    {A : Type u} [CommRing A] [Algebra K A]
    {f g : monomialIsospectralFiberRing K μ →ₐ[K] A}
    (h : ∀ i, f (monomialIsospectralFiberCoordinate K μ i) =
      g (monomialIsospectralFiberCoordinate K μ i)) : f = g := by
  have hcomp : f.comp (monomialIsospectralFiberEval K μ) =
      g.comp (monomialIsospectralFiberEval K μ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, monomialIsospectralFiberEval, orderedChartFiberEval, aeval_X] using h i
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := monomialIsospectralFiberEval_surjective K μ a
  exact DFunLike.congr_fun hcomp p

/-- The basis chart classifies the prescribed standard monomial plane family. -/
theorem monomialChartPoint_toFerrers (h : 0 < μ.card) :
    Spec.map (CommRingCat.ofHom (monomialChartPoint K μ).toRingHom) ≫ ferrersChartInclusion K h D =
      familyToFerrers (S := K) h (namedDiagramAffineFamily K μ) := by
  rw [← chartAffineFamily_toFerrers]
  apply congrArg (familyToFerrers (S := K) h)
  apply AffineFamily.ext
  exact monomialChartPoint_ideal K μ

/-- This is the scheme-theoretic fibre of the isospectral projection at the
monomial family, expressed in affine coordinates. -/
def monomialIsospectralFiberIso [Algebra ℚ K] (h : 0 < μ.card) :
    pullback (familyToFerrers (S := K) h (namedDiagramAffineFamily K μ)) (isospectralToHilbert K h) ≅
      Spec (CommRingCat.of Fiber) :=
  pullback.congrHom (monomialChartPoint_toFerrers K μ h).symm rfl ≪≫
    isospectralChartFiberCoordinateIso K D K h

private theorem monomialFiberProjectionRingHom :
    orderedChartFiberProjectionRingHom K D K = (monomialIsospectralFiberEval K μ).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change orderedChartFiberProjectionRingHom K D K (C a) = aeval (orderedChartFiberCoordinate K D K) (C a)
    rw [orderedChartFiberProjectionRingHom_C, aeval_C]
    rfl
  · intro i
    change orderedChartFiberProjectionRingHom K D K (X i) = aeval (orderedChartFiberCoordinate K D K) (X i)
    rw [orderedChartFiberProjectionRingHom_X, aeval_X]

/-- Evaluation of labelled polynomials is the original ordered projection
of the scheme-theoretic fibre. -/
@[reassoc]
theorem monomialIsospectralFiberIso_inv_toOrderedPoints [Algebra ℚ K] (h : 0 < μ.card) :
    (monomialIsospectralFiberIso K μ h).inv ≫ pullback.snd _ _ ≫ isospectralToOrderedPoints K h =
      Spec.map (CommRingCat.ofHom (monomialIsospectralFiberEval K μ).toRingHom) := by
  unfold monomialIsospectralFiberIso
  simp only [Iso.trans_inv, Category.assoc, pullback.congrHom_inv, pullback.lift_snd_assoc, Category.id_comp]
  change (isospectralChartFiberCoordinateIso K D K h).inv ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap Chart K)) ≫ ferrersChartInclusion K h D)
        (isospectralToHilbert K h) ≫ isospectralToOrderedPoints K h = _
  rw [isospectralChartFiberCoordinateIso_inv_toOrderedPoints, monomialFiberProjectionRingHom]

private theorem monomialChartScaleFixed (a b : Kˣ) : ChartScaleFixed K D K a b :=
  congrArg AlgHom.toRingHom (monomialChartPoint_comp_chartScale K μ a b)

/-- The exact algebra action of rescaling the two plane coordinates. -/
abbrev monomialIsospectralFiberScale (a b : Kˣ) : Fiber →ₐ[K] Fiber :=
  orderedChartFiberScale K D K a b (monomialChartScaleFixed K μ a b)

/-- The torus representation on the monomial fibre. -/
def monomialIsospectralFiberTorusRepresentation : Representation K (Kˣ × Kˣ) Fiber :=
  orderedChartFiberTorusRepresentation K D K (monomialChartScaleFixed K μ)

theorem monomialIsospectralFiberScale_eval (a b : Kˣ) (p : OrderedCoordinateRing K μ.card) :
    monomialIsospectralFiberScale K μ a b (monomialIsospectralFiberEval K μ p) =
      monomialIsospectralFiberEval K μ (orderedScale (a : K) (b : K) μ.card p) :=
  DFunLike.congr_fun (orderedChartFiberScale_comp_eval K D K a b (monomialChartScaleFixed K μ a b)) p

@[simp]
theorem monomialIsospectralFiberScale_coordinate (a b : Kˣ) (i : OrderedLabel.{u} μ.card × Bool) :
    monomialIsospectralFiberScale K μ a b (monomialIsospectralFiberCoordinate K μ i) =
      CycleForm.pencilWeights (a : K) (b : K) i.2 • monomialIsospectralFiberCoordinate K μ i :=
  orderedChartFiberScale_coordinate K D K a b (monomialChartScaleFixed K μ a b) i

/-- The label representation on the monomial fibre. -/
abbrev monomialIsospectralFiberLabelRepresentation (h : 0 < μ.card) :
    Representation K (Equiv.Perm (OrderedLabel.{u} μ.card)) Fiber :=
  orderedChartFiberLabelRepresentation K D K h

theorem monomialIsospectralFiberLabelRepresentation_eval (h : 0 < μ.card)
    (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) (p : OrderedCoordinateRing K μ.card) :
    monomialIsospectralFiberLabelRepresentation K μ h σ (monomialIsospectralFiberEval K μ p) =
      monomialIsospectralFiberEval K μ (rename (fun i : OrderedLabel.{u} μ.card × Bool ↦ (σ i.1, i.2)) p) :=
  (DFunLike.congr_fun (orderedChartFiberEval_comp_relabel K D K σ) p).symm

theorem monomialIsospectralFiberTorus_comm_label (h : 0 < μ.card) (a b : Kˣ)
    (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) :
    Commute (monomialIsospectralFiberTorusRepresentation K μ (a, b))
      (monomialIsospectralFiberLabelRepresentation K μ h σ) := by
  exact congrArg AlgHom.toLinearMap
    (orderedChartFiberScale_comm_relabel K D K a b (monomialChartScaleFixed K μ a b) σ)

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The ideal of ordered coordinates of the monomial isospectral fibre is
homogeneous for the horizontal and vertical degrees separately. -/
theorem monomialIsospectralFiberEval_ker_isBihomogeneous [Infinite K] :
    (RingHom.ker (monomialIsospectralFiberEval K μ).toRingHom).IsHomogeneous
      (weightedHomogeneousSubmodule K (orderedVariableBidegree (n := μ.card))) := by
  apply orderedIdeal_isBihomogeneous_of_scaleStable
  intro a b p hp
  apply RingHom.mem_ker.mpr
  change monomialIsospectralFiberEval K μ (orderedScale (a : K) (b : K) μ.card p) = 0
  have hp0 : monomialIsospectralFiberEval K μ p = 0 := RingHom.mem_ker.mp hp
  rw [← monomialIsospectralFiberScale_eval, hp0, map_zero]

end QtSelection.Geometry.MonomialChart.Atlas
