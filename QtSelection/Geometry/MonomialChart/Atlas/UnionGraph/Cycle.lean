import QtSelection.Geometry.MonomialChart.Atlas.CycleMultiplication
import QtSelection.Geometry.MonomialChart.Representable.UnionCycleForm

/-!
# Conservation of the characteristic form at disjoint union chart points
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]

/-- The characteristic coefficient morphism evaluated at an affine chart point. -/
theorem chartPoint_comp_ferrersCycleMap {n : ℕ} (hn : 0 < n) (D : FerrersIndex.{u} n)
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn D ≫
        ferrersCycleMap S hn =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval (fun p : CycleIndex.{u} n ↦
          cycleCoefficient p (pointOfHom f).cycleForm) :
            MvPolynomial (CycleIndex.{u} n) S →ₐ[S] R).toRingHom) := by
  rw [ferrersChartInclusion_comp_ferrersCycleMap]
  unfold chartCycleMap
  rw [spec_algHom_comp, eval_cycleCoefficientHom]

/-- On charts, the coefficient morphism of the actual union is the product
of the two coefficient morphisms, over arbitrary affine coefficients. -/
theorem unionChartPoint_comp_ferrersCycleMap {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
    (g : CoordinateRing S (ferrersWords E) →ₐ[S] R)
    (k : CoordinateRing S (ferrersWords F) →ₐ[S] R)
    (h : IsCoprime (homEquivChartIdeal f).val (homEquivChartIdeal g).val)
    (hk : (homEquivChartIdeal k).val = (homEquivChartIdeal f).val ⊓ (homEquivChartIdeal g).val) :
    let left := Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn D ≫
      ferrersCycleMap S hn
    let right := Spec.map (CommRingCat.ofHom g.toRingHom) ≫ ferrersChartInclusion S hm E ≫
      ferrersCycleMap S hm
    ∀ hBase : left ≫ cycleCoefficientToBase S n = right ≫ cycleCoefficientToBase S m,
      Spec.map (CommRingCat.ofHom k.toRingHom) ≫
          ferrersChartInclusion S (Nat.add_pos_left hn m) F ≫
            ferrersCycleMap S (Nat.add_pos_left hn m) =
        pullback.lift left right hBase ≫ cycleMultiply S n m := by
  dsimp only
  intro hBase
  let l : MvPolynomial (CycleIndex.{u} n) S →ₐ[S] R :=
    MvPolynomial.aeval (fun p ↦ cycleCoefficient p (pointOfHom f).cycleForm)
  let r : MvPolynomial (CycleIndex.{u} m) S →ₐ[S] R :=
    MvPolynomial.aeval (fun p ↦ cycleCoefficient p (pointOfHom g).cycleForm)
  have hLeft := chartPoint_comp_ferrersCycleMap hn D f
  have hRight := chartPoint_comp_ferrersCycleMap hm E g
  have hlr : Spec.map (CommRingCat.ofHom l.toRingHom) ≫ cycleCoefficientToBase S n =
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ cycleCoefficientToBase S m := by
    exact (congrArg (fun a ↦ a ≫ cycleCoefficientToBase S n) hLeft).symm.trans
      (hBase.trans (congrArg (fun a ↦ a ≫ cycleCoefficientToBase S m) hRight))
  let pair := pullback.lift
    (Spec.map (CommRingCat.ofHom l.toRingHom)) (Spec.map (CommRingCat.ofHom r.toRingHom)) hlr
  have hPair : pullback.lift _ _ hBase = pair := by
    apply pullback.hom_ext
    · simpa only [pair, pullback.lift_fst] using hLeft
    · simpa only [pair, pullback.lift_snd] using hRight
  rw [hPair, chartPoint_comp_ferrersCycleMap]
  unfold pair
  rw [pullback_lift_comp_cycleMultiply, eval_cycleMultiplicationHom]
  have hL (i : CycleIndex.{u} n) : l (MvPolynomial.X i) =
      cycleCoefficient i (pointOfHom f).cycleForm :=
    MvPolynomial.aeval_X _ i
  have hR (j : CycleIndex.{u} m) : r (MvPolynomial.X j) =
      cycleCoefficient j (pointOfHom g).cycleForm :=
    MvPolynomial.aeval_X _ j
  have hCL : cycleFormOfCoefficients (fun i : CycleIndex.{u} n ↦
      cycleCoefficient i (pointOfHom f).cycleForm) = (pointOfHom f).cycleForm :=
    cycleFormOfCoefficients_form _ _ (by simp)
  have hCR : cycleFormOfCoefficients (fun j : CycleIndex.{u} m ↦
      cycleCoefficient j (pointOfHom g).cycleForm) = (pointOfHom g).cycleForm :=
    cycleFormOfCoefficients_form _ _ (by simp)
  simp only [hL, hR, hCL, hCR]
  exact congrArg (fun C : Polynomial (MvPolynomial Bool R) ↦
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (fun p : CycleIndex.{u} (n + m) ↦ cycleCoefficient p C) :
        MvPolynomial (CycleIndex.{u} (n + m)) S →ₐ[S] R).toRingHom))
      (MatrixPoint.cycleForm_of_disjointUnion (pointOfHom f) (pointOfHom g) (pointOfHom k) h hk)

end QtSelection.Geometry.MonomialChart.Atlas
