import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualAffineEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartResidualActualCoefficient

/-!
# Equality of the canonical and residual evaluations on the same affine open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical NestedCommutator

universe u

set_option backward.isDefEq.respectTransparency true

set_option quotPrecheck false
set_option hygiene false
local notation "X" => nestedHilbertScheme S n (n + 1)
local notation "ω" => nestedHilbertCanonicalSheaf S n
local notation "L" => nestedResidualSheaf S n
local notation "q" => Spec.map (CommRingCat.ofHom f.toRingHom) ≫
  nestedChartToGlobal S D E hn (Nat.succ_pos n)
local notation "q'" => Spec.map (CommRingCat.ofHom g.toRingHom) ≫
  nestedChartToGlobal S D' E' hn (Nat.succ_pos n)
local notation "h" => nestedResidualRefinement_overBase S D E hn f
local notation "h'" => nestedResidualRefinement_overBase S D' E' hn g
local notation "F" => chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf
local notation "G" => chartAffineOpenCanonicalActualEquiv S D' E' hDE' ix' hs' hn g hg
set_option hygiene true

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n)
  (D D' : FerrersIndex.{u} n) (E E' : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (hDE' : D'.down.val.cells ⊆ E'.down.val.cells)
  (ix ix' : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i, ferrersWords E (ix (some i)) = ferrersWords D i)
  (hs' : ∀ i, ferrersWords E' (ix' (some i)) = ferrersWords D' i)
  {T : Type u} [CommRing T] [Algebra S T]
  (f : nestedChartRing S D E →ₐ[S] T) (g : nestedChartRing S D' E' →ₐ[S] T)
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))]
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom g.toRingHom))]
  (hf : f.toRingHom.FormallyEtale) (hg : g.toRingHom.FormallyEtale)

/-- Two compatible Ferrers factorizations of the same affine open give
the same scalar evaluation on the actual canonical and residual sections. -/
theorem nestedCanonicalResidualAffineEvaluation_overlap (he : q = q')
    (x : Γ(ω, (q).opensRange)) (y : Γ(L, (q).opensRange)) :
    let hU : (q).opensRange = (q').opensRange := by
      exact SetLike.coe_injective (congrArg (fun z : Spec (CommRingCat.of T) ⟶ X ↦ Set.range z) he)
    (X).presheaf.map (eqToHom hU.symm).op (nestedCanonicalResidualAffineEvaluation S T (q) (h) (F) x y) =
      nestedCanonicalResidualAffineEvaluation S T (q') (h') (G)
        ((ω).presheaf.map (eqToHom hU.symm).op x) ((L).presheaf.map (eqToHom hU.symm).op y) :=
  nestedCanonicalResidualAffineEvaluation_eq_of_affinePoint_eq S T (h) (h') he (F) (G)
    (chartAffineOpenCanonicalActualEquiv_overlap hn D D' E E' hDE hDE' ix ix' hs hs' f g hf hg he) x y

end QtSelection.Geometry.MonomialChart.Atlas
