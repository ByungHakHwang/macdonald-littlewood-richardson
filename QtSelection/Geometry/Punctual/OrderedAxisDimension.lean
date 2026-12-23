import QtSelection.Geometry.Punctual.AxisSupportField
import QtSelection.Geometry.Punctual.FinitePointDescentDimension
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ReducedChart

/-!
# Dimension of the axis-zero locus on an isospectral Hilbert chart
-/

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart Representable Punctual CycleForm

universe u

noncomputable section

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "C" => CoordinateRing K (ferrersWords D)
local notation "A" => reducedOrderedChartRing K D

/-- The ordered coordinate of a label in a reduced isospectral Hilbert chart.
The Boolean `false` denotes the first coordinate and `true` the second. -/
abbrev orderedChartAxisCoordinate (axis : Bool) (i : OrderedLabel.{u} n) : A :=
  Ideal.Quotient.mk _ (orderedChartPointHom K D (MvPolynomial.X (i, axis)))

/-- The ideal imposing vanishing of the chosen coordinate at every label. -/
def orderedChartAxisIdeal (axis : Bool) : Ideal A :=
  Ideal.span (Set.range (orderedChartAxisCoordinate K D axis))

private theorem chartCoefficients_mem_field_of_definedOver (hn : 0 < n)
    {L : Type u} [Field L] [Algebra K L] (f : C →ₐ[K] L) (E : IntermediateField K L)
    (h : (chartAffineFamily f (by simp) : AffineFamily PlaneVar L n).IsDefinedOver E) :
    ∀ a, f a ∈ E := by
  obtain ⟨G, hG⟩ := h
  let j := ferrersChartInclusion K hn D
  let t := Spec.algebraMap E L
  let a := Spec.map (CommRingCat.ofHom f.toRingHom)
  let y := familyToFerrers (S := K) hn G
  have hy : t ≫ y = a ≫ j := by
    have h' := familyToFerrers_natural (S := K) hn G E.val
    change familyToFerrers (S := K) hn (G.baseChange (algebraMap E L)) = t ≫ y at h'
    rw [hG, chartAffineFamily_toFerrers] at h'
    exact h'.symm
  have hImage : Set.range y ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    let v : Spec (CommRingCat.of L) := ⟨⊥, Ideal.isPrime_bot⟩
    have hv : t v = z := Subsingleton.elim _ _
    refine ⟨a v, ?_⟩
    exact (congrArg (fun m : Spec (CommRingCat.of L) ⟶ ferrersScheme K hn ↦ m v) hy).symm.trans
      (congrArg y hv)
  let y' := IsOpenImmersion.lift j y hImage
  have hy' : t ≫ y' = a := by
    apply (cancel_mono j).mp
    rw [Category.assoc, IsOpenImmersion.lift_fac]
    exact hy
  rw [← Spec.map_preimage y'] at hy'
  change Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫ Spec.map (Spec.preimage y') =
    Spec.map (CommRingCat.ofHom f.toRingHom) at hy'
  rw [← Spec.map_comp] at hy'
  have hRing := congrArg CommRingCat.Hom.hom (Spec.map_injective hy')
  intro r
  let z := (Spec.preimage y').hom r
  have hz : (algebraMap E L) z = f r := DFunLike.congr_fun hRing r
  exact hz ▸ z.property

/-- Each affine chart of the actual ordered isospectral Hilbert scheme has
axis-zero dimension at most the length. The statement is over any
characteristic-zero field and holds for either coordinate axis. -/
theorem ringKrullDim_orderedChartAxisQuotient_le [CharZero K] (hn : 0 < n) (axis : Bool) :
    ringKrullDim (A ⧸ orderedChartAxisIdeal K D axis) ≤ (n : WithBot ℕ∞) := by
  classical
  let J := orderedChartAxisIdeal K D axis
  let B := A ⧸ J
  let : Algebra K A := ((algebraMap C A).comp (algebraMap K C)).toAlgebra
  let : IsScalarTower K C A := IsScalarTower.of_algebraMap_eq fun k : K ↦
    show algebraMap K A k = algebraMap C A (algebraMap K C k) from rfl
  let : Module.Finite C A := reducedOrderedChartRing_finite K D hn
  let q : A →ₐ[K] B := Ideal.Quotient.mkₐ K J
  let : Module.Finite C B :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ C J).toLinearMap
      (Ideal.Quotient.mkₐ_surjective C J)
  let : Algebra.FiniteType K B := Algebra.FiniteType.trans (S := C) inferInstance inferInstance
  let φ : C →ₐ[K] B := q.comp (IsScalarTower.toAlgHom K C A)
  have hIntegral : φ.IsIntegral := by
    change (algebraMap C B).IsIntegral
    exact RingHom.IsIntegral.of_finite (RingHom.finite_algebraMap.mpr inferInstance)
  apply ringKrullDim_le_of_integral_geometricPoint_descent φ hIntegral n
  intro L _ _ _ g
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let : Infinite K := Infinite.of_injective (fun i : ℕ ↦ (i : K)) Nat.cast_injective
  let eval := g.comp q
  let f := g.comp φ
  let p (i : OrderedLabel.{u} n) : L × L :=
    (eval (orderedChartAxisCoordinate K D false i), eval (orderedChartAxisCoordinate K D true i))
  let F : AffineFamily PlaneVar L n := chartAffineFamily f (by simp)
  have hEval (a : OrderedCoordinateRing K n) :
      eval (Ideal.Quotient.mk _ (orderedChartPointHom K D a)) = orderedPointEval K p a := by
    let v := eval.toRingHom.comp ((Ideal.Quotient.mk _).comp (orderedChartPointHom K D))
    change v a = _
    have hv : v = (orderedPointEval K p).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro k
        have hk := orderedChartCoefficient_relation K D (MvPolynomial.C k)
        rw [show cycleCoefficientHom K n (ferrersWords D) (MvPolynomial.C k) = algebraMap K C k by
              exact AlgHom.commutes _ k,
            show orderedCycleCoefficientHom K n (MvPolynomial.C k) = MvPolynomial.C k by
              exact AlgHom.commutes _ k] at hk
        change eval (Ideal.Quotient.mk _ (orderedChartPointHom K D (MvPolynomial.C k))) =
          orderedPointEval K p (MvPolynomial.C k)
        rw [← hk]
        exact (eval.commutes k).trans ((orderedPointEval K p).commutes k).symm
      · rintro ⟨i, b⟩
        cases b <;> simp [v, orderedPointEval, p]
    rw [hv]
    rfl
  have hForm : planeFamilyForm F = orderedPointForm p := by
    rw [planeFamilyForm_chartAffineFamily]
    apply (chartOrderedPoint_compatible_iff K hn D f p).mp
    rw [Category.assoc, ferrersChartInclusion_comp_ferrersCycleMap]
    unfold chartCycleMap orderedPointOf orderedCycleMap
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun h : MvPolynomial (CycleIndex.{u} n) K →+* L ↦ Spec.map (CommRingCat.ofHom h))
    apply RingHom.ext
    intro r
    change eval (Ideal.Quotient.mk _ (orderedChartInputHom K D
      (cycleCoefficientHom K n (ferrersWords D) r))) = _
    rw [orderedChartCoefficient_relation K D, hEval]
    rfl
  have hAxis (i : OrderedLabel.{u} n) : (if axis then (p i).2 else (p i).1) = 0 := by
    have hMem : orderedChartAxisCoordinate K D axis i ∈ J :=
      Ideal.subset_span ⟨i, rfl⟩
    have hZero : eval (orderedChartAxisCoordinate K D axis i) = 0 := by
      change g (Ideal.Quotient.mk J (orderedChartAxisCoordinate K D axis i)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hMem, map_zero]
    cases axis <;> exact hZero
  obtain ⟨E, hd, hE⟩ := exists_axisOrderedSupport_fieldOfDefinition (K := K) F p hForm axis hAxis
  exact ⟨E, hd, chartCoefficients_mem_field_of_definedOver K D hn f E hE⟩

end

end QtSelection.Geometry.MonomialChart.Atlas
