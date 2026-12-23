import QtSelection.Geometry.GraphOpenClosure.PointedAffine
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.RegularVanishing
import QtSelection.Geometry.MonomialTangent.TraceBridge.RegularEvaluation

/-!
# Tangent isotropy on the smooth graph closure

The vanishing of the signed regular trace form gives the corresponding
identity for pairs of first-order points on a smooth affine chart of the
actual disjoint-union graph closure.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TrivSqZeroExt

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable TraceBridge SymplecticReduction

universe u

variable {S R K : Type u} [CommRing S] [IsNoetherianRing S] [CommRing R] [Algebra S R]
variable [Field K] [Algebra S K] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable [IsReduced R] [Algebra.IsStandardSmooth S R]
variable {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m} {F : FerrersIndex.{u} (n + m)}
variable (a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure S hn hm h) [hOpen : IsOpenImmersion a]
variable (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
variable (g : CoordinateRing S (ferrersWords E) →ₐ[S] R)
variable (k : CoordinateRing S (ferrersWords F) →ₐ[S] R)
variable (ha : a ≫ (globalUnionGraphMap S hn hm h).imageι =
  familyTriplePoint (S := S) hn hm h (chartAffineFamily f (by simp))
    (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp)))

include hOpen ha in
/-- The product trace pairing with the negative output sign vanishes on
every pair of dual-number tangent lifts in the smooth graph chart. -/
theorem signed_traceForm_eq_zero_on_unionGraphClosure
    (e : R →ₐ[S] K) (p q : R →ₐ[S] DualNumber K)
    (hp : (fstHom S K K).comp p = e) (hq : (fstHom S K K).comp q = e) :
    traceForm (chartMatrixDirection (pointOfHom (p.comp f)))
        (chartMatrixDirection (pointOfHom (q.comp f))) +
      traceForm (chartMatrixDirection (pointOfHom (p.comp g)))
        (chartMatrixDirection (pointOfHom (q.comp g))) -
      traceForm (chartMatrixDirection (pointOfHom (p.comp k)))
        (chartMatrixDirection (pointOfHom (q.comp k))) = 0 := by
  have hzero := signed_regularTraceForm_eq_zero_on_unionGraphClosure hn hm h a f g k ha
  have heval := congrArg (evaluateKaehlerTwoFormOnLifts e p q hp hq) hzero
  have hf {N : ℕ} {B : FerrersIndex.{u} N} (b : CoordinateRing S (ferrersWords B) →ₐ[S] R) :
      evaluateKaehlerTwoFormOnLifts e p q hp hq (pullbackRegularChartTraceForm b) =
        traceForm (chartMatrixDirection (pointOfHom (p.comp b)))
          (chartMatrixDirection (pointOfHom (q.comp b))) :=
    (evaluate_pullbackRegularChartTraceFormOnLifts b e p q hp hq).trans
      (evaluateRegularChartTraceFormOnLifts_eq_traceForm (e.comp b) (p.comp b) (q.comp b)
        (congrArg (fun t : R →ₐ[S] K ↦ t.comp b) hp)
        (congrArg (fun t : R →ₐ[S] K ↦ t.comp b) hq))
  simpa only [map_sub, map_add, map_zero, hf f, hf g, hf k] using heval

/-- The structure morphism of the union graph closure over the coefficient base. -/
abbrev globalUnionGraphClosureToBase (S : Type u) [CommRing S]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m) :
    globalUnionGraphClosure S hn hm h ⟶ Spec (CommRingCat.of S) :=
  (globalUnionGraphMap S hn hm h).imageι ≫ pullback.snd _ _ ≫ ferrersToBase S h

end QtSelection.Geometry.MonomialChart.Atlas
