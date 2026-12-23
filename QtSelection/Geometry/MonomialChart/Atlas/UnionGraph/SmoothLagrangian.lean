import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothDimension
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothTangentMap

/-!
# Lagrangian tangents of the smooth graph closure

The differential of the graph closure immersion on a smooth affine chart
has half the ambient dimension, and its image equals its orthogonal
complement for the signed trace form.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable TraceBridge

universe u

variable {K R : Type u} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m} {F : FerrersIndex.{u} (n + m)}

omit [IsAlgClosed K] in
private theorem pointDerivation_eq_orthogonal_of_finrank_half {A₁ A₂ A₃ : Type u}
    [CommRing A₁] [Algebra K A₁] [CommRing A₂] [Algebra K A₂] [CommRing A₃] [Algebra K A₃]
    (e₁ : A₁ →ₐ[K] K) (e₂ : A₂ →ₐ[K] K) (e₃ : A₃ →ₐ[K] K)
    [FiniteDimensional K ((PointDerivation e₁ × PointDerivation e₂) × PointDerivation e₃)]
    (B : LinearMap.BilinForm K ((PointDerivation e₁ × PointDerivation e₂) × PointDerivation e₃))
    (hB : B.Nondegenerate)
    (L : Submodule K ((PointDerivation e₁ × PointDerivation e₂) × PointDerivation e₃))
    (hL : L ≤ B.orthogonal L)
    (hDim : 2 * Module.finrank K L =
      Module.finrank K ((PointDerivation e₁ × PointDerivation e₂) × PointDerivation e₃)) :
    L = B.orthogonal L :=
  eq_orthogonal_of_le_of_finrank_half B hB L hL hDim

set_option maxHeartbeats 1000000 in
/-- On any standard smooth affine chart of the actual graph closure, the
tangent image of the graph immersion is Lagrangian. -/
theorem unionGraphChartTangentMap_range_eq_orthogonal [Algebra.IsStandardSmooth K R]
    (a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm h) [IsOpenImmersion a]
    (f : CoordinateRing K (ferrersWords D) →ₐ[K] R)
    (g : CoordinateRing K (ferrersWords E) →ₐ[K] R)
    (k : CoordinateRing K (ferrersWords F) →ₐ[K] R)
    (ha : a ≫ (globalUnionGraphMap K hn hm h).imageι =
      familyTriplePoint (S := K) hn hm h (chartAffineFamily f (by simp))
        (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp)))
    (e : R →ₐ[K] K) :
    LinearMap.range (unionGraphChartTangentMap f g k e) =
      (unionGraphChartSignedPairing f g k e).orthogonal
        (LinearMap.range (unionGraphChartTangentMap f g k e)) := by
  let : _root_.IsReduced R := isReduced_of_isStandardSmooth K R
  let : Nontrivial R := ⟨⟨0, 1, by
    intro h01
    exact zero_ne_one (by simpa only [map_zero, map_one] using congrArg e h01)⟩⟩
  let : FiniteDimensional K (PointDerivation (e.comp f)) :=
    finiteDimensional_chartDerivation (e.comp f)
  let : FiniteDimensional K (PointDerivation (e.comp g)) :=
    finiteDimensional_chartDerivation (e.comp g)
  let : FiniteDimensional K (PointDerivation (e.comp k)) :=
    finiteDimensional_chartDerivation (e.comp k)
  let : Module.Free K (PointDerivation (e.comp f)) :=
    Module.Free.of_divisionRing K (PointDerivation (e.comp f))
  let : Module.Free K (PointDerivation (e.comp g)) :=
    Module.Free.of_divisionRing K (PointDerivation (e.comp g))
  let : Module.Free K (PointDerivation (e.comp k)) :=
    Module.Free.of_divisionRing K (PointDerivation (e.comp k))
  let : Module.Free K (PointDerivation (e.comp f) × PointDerivation (e.comp g)) :=
    Module.Free.of_divisionRing K (PointDerivation (e.comp f) × PointDerivation (e.comp g))
  let : FiniteDimensional K (PointDerivation (e.comp f) × PointDerivation (e.comp g)) := Module.Finite.prod
  let : FiniteDimensional K (unionGraphChartAmbientTangent f g k e) := Module.Finite.prod
  have hInjective := unionGraphChartTangentMap_injective hn hm h f g k e a ha
  have hIsotropic := unionGraphChartTangentMap_range_le_orthogonal hn hm h f g k e a ha
  have hPairing : (unionGraphChartSignedPairing f g k e).Nondegenerate :=
    signedTriplePairing_nondegenerate
      (pointedChartTraceForm_isAlt (e.comp f)) (pointedChartTraceForm_isAlt (e.comp g))
      (pointedChartTraceForm_isAlt (e.comp k))
      (pointedChartTraceForm_nondegenerate (e.comp f)) (pointedChartTraceForm_nondegenerate (e.comp g))
      (pointedChartTraceForm_nondegenerate (e.comp k))
  have hMapDim : Module.finrank K (LinearMap.range (unionGraphChartTangentMap f g k e)) =
      2 * (n + m) :=
    (LinearMap.finrank_range_of_inj hInjective).trans
      ((finrank_pointedDerivations_eq_finrank_kaehlerDifferential_of_isStandardSmooth e).trans
        (finrank_kaehlerDifferential_unionGraphClosure_chart hn hm h a f g k ha))
  have hAmbientDim : Module.finrank K (unionGraphChartAmbientTangent f g k e) = 4 * (n + m) := by
    change Module.finrank K ((PointDerivation (e.comp f) × PointDerivation (e.comp g)) ×
      PointDerivation (e.comp k)) = _
    rw [Module.finrank_prod, Module.finrank_prod, finrank_chartDerivation (e.comp f),
      finrank_chartDerivation (e.comp g), finrank_chartDerivation (e.comp k)]
    simp only [Fintype.card_ulift, Fintype.card_fin]
    omega
  refine pointDerivation_eq_orthogonal_of_finrank_half (e.comp f) (e.comp g) (e.comp k)
    (unionGraphChartSignedPairing f g k e)
    hPairing (LinearMap.range (unionGraphChartTangentMap f g k e)) hIsotropic ?_
  rw [hMapDim, hAmbientDim]
  omega

/-- Every rational smooth point of the actual graph closure has a Ferrers
tangent presentation whose graph tangent equals its signed orthogonal. -/
theorem exists_lagrangian_tangentPresentation_at_smoothPoint
    (z : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm h)
    (hzBase : z ≫ globalUnionGraphClosureToBase K hn hm h = Spec.algebraMap K K)
    (hz : z (default : PrimeSpectrum K) ∈ (globalUnionGraphClosureToBase K hn hm h).smoothLocus) :
    ∃ (R : CommRingCat.{u}) (A : Algebra K R)
        (a : Spec R ⟶ globalUnionGraphClosure K hn hm h)
        (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m)),
      letI := A
      ∃ (f : CoordinateRing K (ferrersWords D) →ₐ[K] R)
        (g : CoordinateRing K (ferrersWords E) →ₐ[K] R)
        (k : CoordinateRing K (ferrersWords F) →ₐ[K] R) (e : R →ₐ[K] K),
        IsOpenImmersion a ∧ Algebra.IsStandardSmooth K R ∧
        (Spec.map (CommRingCat.ofHom (R := R) (S := K) e.toRingHom) ≫ a = z) ∧
        (a ≫ (globalUnionGraphMap K hn hm h).imageι =
          familyTriplePoint (S := K) hn hm h (chartAffineFamily f (by simp))
            (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp))) ∧
        LinearMap.range (unionGraphChartTangentMap f g k e) =
          (unionGraphChartSignedPairing f g k e).orthogonal
            (LinearMap.range (unionGraphChartTangentMap f g k e)) := by
  obtain ⟨R, A, a, D, E, F, f, g, k, haOpen, hStd, _, hza, haBase, ha⟩ :=
    exists_standardSmoothFerrersChart_at_point K hn hm h _ hz
  let : Algebra K R := A
  let : IsOpenImmersion a := haOpen
  let : Algebra.IsStandardSmooth K R := hStd
  have hzRange : Set.range z ⊆ Set.range a := by
    rintro _ ⟨x, rfl⟩
    exact Subsingleton.elim (default : PrimeSpectrum K) x ▸ hza
  let v := IsOpenImmersion.lift a z hzRange
  have hv : v ≫ a = z := IsOpenImmersion.lift_fac a z hzRange
  have hvBase : v ≫ Spec.algebraMap K R = Spec.algebraMap K K := by
    rw [← haBase, ← Category.assoc, hv, hzBase]
  let equiv := Spec.homEquivAlgHom (R := K) (A := R) (B := K)
  let e := equiv ⟨v, hvBase⟩
  have he : Spec.map (CommRingCat.ofHom (R := R) (S := K) e.toRingHom) = v :=
    congrArg Subtype.val (equiv.symm_apply_apply ⟨v, hvBase⟩)
  exact ⟨R, A, a, D, E, F, f, g, k, e, haOpen, hStd, congrArg (· ≫ a) he |>.trans hv, ha,
    unionGraphChartTangentMap_range_eq_orthogonal hn hm h a f g k ha e⟩

end QtSelection.Geometry.MonomialChart.Atlas
