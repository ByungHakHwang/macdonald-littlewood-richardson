import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalActualCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalFamilyOverlap

/-!
# Comparing the actual canonical evaluation for two affine factorizations
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator

universe u

set_option quotPrecheck false

variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] {n : ℕ}

local notation "X" => nestedHilbertScheme S n (n + 1)
local notation "SpecT" => Spec (CommRingCat.of T)
local notation "α" => nestedHilbertInclusion S n (n + 1)
local notation "F[" q "]" => nestedHilbertFirstFamily S n (n + 1) ((q) ≫ (α))
local notation "G[" q "]" => nestedHilbertSecondFamily S n (n + 1) ((q) ≫ (α))
local notation "h[" q "]" => nestedHilbert_affinePoint_containment S n (q)
local notation "L[" q "]" => AffineFamily.containmentKernel (F[q]) (G[q]) (h[q])

/-- The residual module at an actual affine point of the nested incidence. -/
def nestedChartResidualModuleAt (q : (SpecT) ⟶ (X)) : ModuleCat T :=
  ModuleCat.of T L[q]

omit [Algebra S T] in
private theorem adaptedResidualLineEquivFamily_affinePoint_transport {q q' : (SpecT) ⟶ (X)}
    (hq : q = q') {w : Option (ULift.{u} (Fin n)) → ℕ × ℕ}
    (P : AdaptedNestedPoint T w)
    (hB : P.largerPoint.toOperators.ideal = (G[q]).ideal)
    (hS : P.smallerPoint.toOperators.ideal = (F[q]).ideal)
    (hB' : P.largerPoint.toOperators.ideal = (G[q']).ideal)
    (hS' : P.smallerPoint.toOperators.ideal = (F[q']).ideal)
    (y : L[q]) :
    (adaptedResidualLineEquivFamily P (F[q']) (G[q']) (h[q']) hB' hS').symm
        ((eqToHom (congrArg (nestedChartResidualModuleAt S T) hq)) y) =
      (adaptedResidualLineEquivFamily P (F[q]) (G[q]) (h[q]) hB hS).symm y := by
  subst q'
  rfl

variable {S T}
variable [Algebra ℚ S] (hn : 0 < n)
  (D D' : FerrersIndex.{u} n) (E E' : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (hDE' : D'.down.val.cells ⊆ E'.down.val.cells)
  (ix ix' : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i, ferrersWords E (ix (some i)) = ferrersWords D i)
  (hs' : ∀ i, ferrersWords E' (ix' (some i)) = ferrersWords D' i)
  (f : nestedChartRing S D E →ₐ[S] T) (g : nestedChartRing S D' E' →ₐ[S] T)
  (hf : f.toRingHom.FormallyEtale) (hg : g.toRingHom.FormallyEtale)

local notation "hm" => Nat.succ_pos n
local notation "j" => nestedChartToGlobal S D E hn hm
local notation "j'" => nestedChartToGlobal S D' E' hn hm
local notation "p" => Spec.map (CommRingCat.ofHom (f).toRingHom) ≫ (j)
local notation "p'" => Spec.map (CommRingCat.ofHom (g).toRingHom) ≫ (j')
local notation "P" => adaptedNestedChartPointEquiv S D E ix hs hn hm f
local notation "Q" => adaptedNestedChartPointEquiv S D' E' ix' hs' hn hm g

/-- The native evaluation of top forms on the actual residual module is
independent of the Ferrers chart used to factor the affine point. -/
theorem chartAffineOpenCanonicalActualEquiv_overlap
    (hfg : p = p') (z : ⋀[T]^(2 * (n + 1)) (KaehlerDifferential S T))
    (y : nestedChartResidualModuleAt S T (p)) :
    chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf z y =
    chartAffineOpenCanonicalActualEquiv S D' E' hDE' ix' hs' hn g hg z
      ((eqToHom (congrArg (nestedChartResidualModuleAt S T) hfg)) y) := by
  have hA : nestedChartAmbientPoint S D E hn hm f = nestedChartAmbientPoint S D' E' hn hm g :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (α)) hfg).trans (Category.assoc _ _ _))
  have hb : (P).largerPoint.toOperators.ideal = (G[p]).ideal := by
    simpa only [nestedChartAmbientPoint, Category.assoc] using
      adaptedNestedChartPoint_largerIdeal S D E ix hs hn hm f
  have hs₀ : (P).smallerPoint.toOperators.ideal = (F[p]).ideal := by
    simpa only [nestedChartAmbientPoint, Category.assoc] using
      adaptedNestedChartPoint_smallerIdeal S D E ix hs hn hm f
  have hb' : (Q).largerPoint.toOperators.ideal = (G[p']).ideal := by
    simpa only [nestedChartAmbientPoint, Category.assoc] using
      adaptedNestedChartPoint_largerIdeal S D' E' ix' hs' hn hm g
  have hs₁ : (Q).smallerPoint.toOperators.ideal = (F[p']).ideal := by
    simpa only [nestedChartAmbientPoint, Category.assoc] using
      adaptedNestedChartPoint_smallerIdeal S D' E' ix' hs' hn hm g
  have hb'' : (Q).largerPoint.toOperators.ideal = (G[p]).ideal :=
    hb'.trans (congrArg (fun q : (SpecT) ⟶ (X) ↦ (G[q]).ideal) hfg.symm)
  have hs₂ : (Q).smallerPoint.toOperators.ideal = (F[p]).ideal :=
    hs₁.trans (congrArg (fun q : (SpecT) ⟶ (X) ↦ (F[q]).ideal) hfg.symm)
  change chartAffineOpenCanonicalEquiv S D E ix hs hn f hf hDE z
      ((adaptedResidualLineEquivFamily (P) (F[p]) (G[p]) (h[p]) hb hs₀).symm y) =
    chartAffineOpenCanonicalEquiv S D' E' ix' hs' hn g hg hDE' z
      ((adaptedResidualLineEquivFamily (Q) (F[p']) (G[p']) (h[p']) hb' hs₁).symm _)
  have hY := adaptedResidualLineEquivFamily_affinePoint_transport S T hfg (Q) hb'' hs₂ hb' hs₁ y
  rw [hY]
  exact (chartAffineOpenCanonicalEquiv_overlap_family S D E ix hs hn f hf D' E' ix' hs' g hg
    hA hDE hDE' (F[p]) (G[p]) (h[p]) hb hs₀ hb'' hs₂ z y).symm

end QtSelection.Geometry.MonomialChart.Atlas
