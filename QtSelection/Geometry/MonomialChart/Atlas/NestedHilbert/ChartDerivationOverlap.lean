import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartDerivation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedLiftOverlap

/-!
# Derivations on overlapping actual nested Hilbert charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable NestedCommutator TrivSqZeroExt
open TraceBridge (PointDerivation dualPointOfDerivation dualPointOfDerivation_reduces)

universe u

variable (S : Type u) [CommRing S] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin m))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n) (hm : 0 < m)
  {R : Type u} [CommRing R] [Algebra S R]

local notation "Chart" => nestedChartRing S D E
local notation "Big[" T "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint T))
local notation "Small[" T "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint T))

set_option backward.isDefEq.respectTransparency false

/-- An algebra-valued incidence point considered in the actual ambient
product of the two Hilbert schemes. -/
def nestedChartAmbientPoint (f : AlgHom S (nestedChartRing S D E) R) :
    Spec (CommRingCat.of R) ⟶ nestedHilbertAmbient S n m :=
  Spec.map (CommRingCat.ofHom f.toRingHom) ≫
    nestedChartToGlobal S D E hn hm ≫ nestedHilbertInclusion S n m

private theorem nestedChartAmbientPoint_eq (f : AlgHom S (nestedChartRing S D E) R) :
    nestedChartAmbientPoint S D E hn hm f =
      Spec.map (CommRingCat.ofHom (f.comp (nestedChartQuotient S D E)).toRingHom) ≫
        nestedChartAmbientInclusion S D E hn hm := by
  rw [nestedChartAmbientPoint, nestedChartToGlobal_inclusion, ← Category.assoc]
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (nestedChartQuotient S D E).toRingHom) ≫
      nestedChartAmbientInclusion S D E hn hm = _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The larger adapted ideal is the larger member pulled back from the actual
Hilbert scheme. -/
theorem adaptedNestedChartPoint_largerIdeal (f : AlgHom S (nestedChartRing S D E) R) :
    Big[adaptedNestedChartPointEquiv S D E ix hs hn hm f] =
      (nestedHilbertSecondFamily S n m (nestedChartAmbientPoint S D E hn hm f)).ideal := by
  let p := nestedChartAlgHomEquivMatrixPair S D E hn hm f
  let Q := adaptedNestedChartPointEquiv S D E ix hs hn hm f
  have hQ : (adaptedNestedPointEquiv Q).val.1 =
      p.val.1.reindex ix.symm (fun j ↦ congrArg (ferrersWords E) (ix.apply_symm_apply j)) := by
    unfold Q adaptedNestedChartPointEquiv
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  change Q.largerPoint.toOperators.ideal = _
  change Q.largerPoint = _ at hQ
  rw [hQ, MatrixPoint.reindex_ideal, nestedChartAmbientPoint_eq, nestedHilbertSecondFamily_baseChange,
    nestedHilbertSecondFamily_chartPair]
  exact pairSecondPoint_ideal S D E hm (f.comp (nestedChartQuotient S D E))

/-- The smaller adapted ideal is the smaller member pulled back from the
actual Hilbert scheme. -/
theorem adaptedNestedChartPoint_smallerIdeal (f : AlgHom S (nestedChartRing S D E) R) :
    Small[adaptedNestedChartPointEquiv S D E ix hs hn hm f] =
      (nestedHilbertFirstFamily S n m (nestedChartAmbientPoint S D E hn hm f)).ideal := by
  let p := nestedChartAlgHomEquivMatrixPair S D E hn hm f
  let Q := adaptedNestedChartPointEquiv S D E ix hs hn hm f
  have hQ : (adaptedNestedPointEquiv Q).val.2 =
      p.val.2.reindex (Equiv.refl _) (fun i ↦ hs i) := by
    unfold Q adaptedNestedChartPointEquiv
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  change Q.smallerPoint.toOperators.ideal = _
  change Q.smallerPoint = _ at hQ
  rw [hQ, MatrixPoint.reindex_ideal, nestedChartAmbientPoint_eq, nestedHilbertFirstFamily_baseChange,
    nestedHilbertFirstFamily_chartPair]
  exact pairFirstPoint_ideal S D E hn (f.comp (nestedChartQuotient S D E))

/-- The dual lift associated to a derivation, expressed in the adapted
coordinates of its nested chart. -/
def chartPointAdaptedDualLift (f : AlgHom S (nestedChartRing S D E) R) (a : PointDerivation f) :
    AdaptedDualLifts (adaptedNestedChartPointEquiv S D E ix hs hn hm f) :=
  ⟨adaptedNestedChartPointEquiv S D E ix hs hn hm (dualPointOfDerivation f a), by
    rw [← show (fstHom S R R).toRingHom = (fstHom R R R).toRingHom from rfl,
        ← adaptedNestedChartPointEquiv_comp S D E ix hs hn hm _ (fstHom S R R),
        dualPointOfDerivation_reduces]⟩

theorem chartPointDerivationLinearEquivSlice_eq_dualLift
    (f : AlgHom S (nestedChartRing S D E) R) (a : PointDerivation f) :
    chartPointDerivationLinearEquivSlice S D E ix hs hn hm f a =
      adaptedDualLiftEquivSlice _ (chartPointAdaptedDualLift S D E ix hs hn hm f a) :=
  rfl

section Overlap

variable (D' : FerrersIndex.{u} n) (E' : FerrersIndex.{u} m)
  (ix' : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin m))
  (hs' : ∀ i : ULift.{u} (Fin n), ferrersWords E' (ix' (some i)) = ferrersWords D' i)
  (f : AlgHom S (nestedChartRing S D E) R) (g : AlgHom S (nestedChartRing S D' E') R)
  (hfg : nestedChartAmbientPoint S D E hn hm f = nestedChartAmbientPoint S D' E' hn hm g)

local notation "AdaptedP" => adaptedNestedChartPointEquiv S D E ix hs hn hm f
local notation "AdaptedQ" => adaptedNestedChartPointEquiv S D' E' ix' hs' hn hm g

include hfg in
private theorem overlap_largerIdeal : Big[AdaptedP] = Big[AdaptedQ] := by
  rw [adaptedNestedChartPoint_largerIdeal, adaptedNestedChartPoint_largerIdeal, hfg]

include hfg in
private theorem overlap_smallerIdeal : Small[AdaptedP] = Small[AdaptedQ] := by
  rw [adaptedNestedChartPoint_smallerIdeal, adaptedNestedChartPoint_smallerIdeal, hfg]

set_option maxHeartbeats 2200000 in
/-- Derivations presenting the same actual nested dual-number family agree
under the intrinsic normalized tangent transition between the two charts. -/
theorem chartPointDerivationLinearEquivSlice_overlap
    (a : PointDerivation f) (b : PointDerivation g)
    (hab : nestedChartAmbientPoint S D E hn hm (dualPointOfDerivation f a) =
      nestedChartAmbientPoint S D' E' hn hm (dualPointOfDerivation g b)) :
    adaptedGaugeSliceTransition AdaptedP AdaptedQ
      (overlap_largerIdeal S D E ix hs hn hm D' E' ix' hs' f g hfg)
      (overlap_smallerIdeal S D E ix hs hn hm D' E' ix' hs' f g hfg)
      (chartPointDerivationLinearEquivSlice S D E ix hs hn hm f a) =
    chartPointDerivationLinearEquivSlice S D' E' ix' hs' hn hm g b := by
  rw [chartPointDerivationLinearEquivSlice_eq_dualLift, chartPointDerivationLinearEquivSlice_eq_dualLift]
  apply adaptedGaugeSliceTransition_dualLifts
  · change Big[adaptedNestedChartPointEquiv S D E ix hs hn hm (dualPointOfDerivation f a)] =
      Big[adaptedNestedChartPointEquiv S D' E' ix' hs' hn hm (dualPointOfDerivation g b)]
    rw [adaptedNestedChartPoint_largerIdeal, adaptedNestedChartPoint_largerIdeal, hab]
  · change Small[adaptedNestedChartPointEquiv S D E ix hs hn hm (dualPointOfDerivation f a)] =
      Small[adaptedNestedChartPointEquiv S D' E' ix' hs' hn hm (dualPointOfDerivation g b)]
    rw [adaptedNestedChartPoint_smallerIdeal, adaptedNestedChartPoint_smallerIdeal, hab]

end Overlap

end QtSelection.Geometry.MonomialChart.Atlas
