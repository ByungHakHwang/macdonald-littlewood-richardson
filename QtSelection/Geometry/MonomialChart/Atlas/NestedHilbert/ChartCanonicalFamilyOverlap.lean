import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalAffineOverlap

/-!
# Frame-independent canonical evaluation on the embedded residual kernel
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator QuadraticChart

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n) {R : Type u} [CommRing R] [Algebra S R]
  (f : AlgHom S (nestedChartRing S D E) R) (hf : f.toRingHom.FormallyEtale)
  (D' : FerrersIndex.{u} n) (E' : FerrersIndex.{u} (n + 1))
  (ix' : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs' : ∀ i : ULift.{u} (Fin n), ferrersWords E' (ix' (some i)) = ferrersWords D' i)
  (g : AlgHom S (nestedChartRing S D' E') R) (hg : g.toRingHom.FormallyEtale)

local notation "P" => adaptedNestedChartPointEquiv S D E ix hs hn (Nat.succ_pos n) f
local notation "Q" => adaptedNestedChartPointEquiv S D' E' ix' hs' hn (Nat.succ_pos n) g

/-- When two Ferrers frames represent the same embedded pair on an
affine refinement, the native canonical evaluation on its actual residual
quotient kernel is independent of the frame. -/
theorem chartAffineOpenCanonicalEquiv_overlap_family
    (hfg : nestedChartAmbientPoint S D E hn (Nat.succ_pos n) f =
      nestedChartAmbientPoint S D' E' hn (Nat.succ_pos n) g)
    (hDE : D.down.val.cells ⊆ E.down.val.cells) (hDE' : D'.down.val.cells ⊆ E'.down.val.cells)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R (n + 1)) (h : G.ideal ≤ F.ideal)
    (hBig : (P).largerPoint.toOperators.ideal = G.ideal)
    (hSmall : (P).smallerPoint.toOperators.ideal = F.ideal)
    (hBig' : (Q).largerPoint.toOperators.ideal = G.ideal)
    (hSmall' : (Q).smallerPoint.toOperators.ideal = F.ideal)
    (z : ⋀[R]^(2 * (n + 1)) (KaehlerDifferential S R)) (y : AffineFamily.containmentKernel F G h) :
    chartAffineOpenCanonicalEquiv S D' E' ix' hs' hn g hg hDE' z
        ((adaptedResidualLineEquivFamily Q F G h hBig' hSmall').symm y) =
      chartAffineOpenCanonicalEquiv S D E ix hs hn f hf hDE z
        ((adaptedResidualLineEquivFamily P F G h hBig hSmall).symm y) := by
  let e := adaptedResidualLineEquivFamily P F G h hBig hSmall
  let e' := adaptedResidualLineEquivFamily Q F G h hBig' hSmall'
  let a := e.symm y
  let hL := hBig.trans hBig'.symm
  let hS := hSmall.trans hSmall'.symm
  let w := adaptedResidualLineTransition P Q hL hS
  have hw : e' (w a) = e a :=
    adaptedResidualLineEquivFamily_transition P F G h hBig hSmall Q hBig' hSmall' a
  have ha : e'.symm y = w a := e'.injective ((e'.apply_symm_apply y).trans
    ((hw.trans (e.apply_symm_apply y)).symm))
  let v := chartAffineOpenCanonicalEquiv S D' E' ix' hs' hn g hg hDE' z
  have hPair := chartAffineOpenCanonicalEquiv_overlap S D E ix hs hn f hf
    D' E' ix' hs' g hg hfg hL hS hDE hDE' z a
  exact (congrArg (fun q : AdaptedResidualLine Q ↦ v q) ha).trans hPair

end QtSelection.Geometry.MonomialChart.Atlas
