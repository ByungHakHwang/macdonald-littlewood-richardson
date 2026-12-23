import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartPointEquiv
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedTangent
import QtSelection.Geometry.MonomialTangent.TraceBridge.ChartDerivation

/-!
# Relative derivations of a compatible nested chart
-/

noncomputable section

open scoped Matrix TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable NestedCommutator TrivSqZeroExt
open TraceBridge (PointDerivation pointDerivationEquivDualLifts dualPointOfDerivation)

universe u

variable (S : Type u) [CommRing S] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin m))
  (hs : ∀ i, ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n) (hm : 0 < m)

local notation "C" => nestedChartRing S D E
local notation "Words" => ferrersWords E ∘ ix
local notation "idC" => AlgHom.id S C

/-- The universal pair of line-preserving coordinate matrices on the chart. -/
def universalAdaptedNestedPoint : AdaptedNestedPoint C Words :=
  adaptedNestedChartPointEquiv S D E ix hs hn hm idC

local notation "U" => universalAdaptedNestedPoint S D E ix hs hn hm


section AtPoint

variable {R : Type u} [CommRing R] [Algebra S R]
variable (f : AlgHom S (nestedChartRing S D E) R)

local notation "P" => adaptedNestedChartPointEquiv S D E ix hs hn hm (R := R) f
local notation "red" => fstHom S R R

private def chartDualLiftEquivAdaptedLift :
    {g : C →ₐ[S] DualNumber R // (red).comp g = f} ≃ AdaptedDualLifts P :=
  (adaptedNestedChartPointEquiv S D E ix hs hn hm (R := DualNumber R)).subtypeEquiv fun g ↦ by
    have h := adaptedNestedChartPointEquiv_comp S D E ix hs hn hm g red
    change (red).comp g = f ↔
      ((adaptedNestedChartPointEquiv S D E ix hs hn hm (R := DualNumber R)) g).map (fstHom R R R).toRingHom = P
    rw [← show (red : DualNumber R →ₐ[S] R).toRingHom = (fstHom R R R).toRingHom from rfl, ← h]
    exact (adaptedNestedChartPointEquiv S D E ix hs hn hm (R := R)).injective.eq_iff.symm

private def chartDerivationSliceEquiv :
    PointDerivation f ≃ AdaptedDirectionSlice P :=
  (pointDerivationEquivDualLifts f).trans
    ((chartDualLiftEquivAdaptedLift S D E ix hs hn hm f).trans (adaptedDualLiftEquivSlice P))

private theorem chartAdaptedDerivation_point (d : PointDerivation f) :
    (adaptedNestedChartPointEquiv S D E ix hs hn hm (R := DualNumber R)) (dualPointOfDerivation f d) =
      AdaptedNestedPoint.map (T := DualNumber R) U ((dualPointOfDerivation f d).toRingHom : C →+* DualNumber R) := by
  have h := adaptedNestedChartPointEquiv_comp S D E ix hs hn hm idC (dualPointOfDerivation f d)
  rwa [AlgHom.comp_id] at h

private theorem chartDerivationSliceEquiv_x (d : PointDerivation f) (i j : Option (ULift.{u} (Fin n))) :
    (chartDerivationSliceEquiv S D E ix hs hn hm f d).val.1.val.1.val i j = d ((U).x.val i j) := by
  rw [chartDerivationSliceEquiv]
  change (adaptedDualLiftEquivSlice P
    ((chartDualLiftEquivAdaptedLift S D E ix hs hn hm f) ((pointDerivationEquivDualLifts f) d))).val.1.val.1.val i j = _
  rw [adaptedDualLiftEquivSlice_x]
  change (((adaptedNestedChartPointEquiv S D E ix hs hn hm (R := DualNumber R)) (dualPointOfDerivation f d)).x.val i j).snd = _
  rw [chartAdaptedDerivation_point]
  rfl

private theorem chartDerivationSliceEquiv_y (d : PointDerivation f) (i j : Option (ULift.{u} (Fin n))) :
    (chartDerivationSliceEquiv S D E ix hs hn hm f d).val.1.val.2.val i j = d ((U).y.val i j) := by
  rw [chartDerivationSliceEquiv]
  change (adaptedDualLiftEquivSlice P
    ((chartDualLiftEquivAdaptedLift S D E ix hs hn hm f) ((pointDerivationEquivDualLifts f) d))).val.1.val.2.val i j = _
  rw [adaptedDualLiftEquivSlice_y]
  change (((adaptedNestedChartPointEquiv S D E ix hs hn hm (R := DualNumber R)) (dualPointOfDerivation f d)).y.val i j).snd = _
  rw [chartAdaptedDerivation_point]
  rfl

private theorem chartDerivationSliceEquiv_vector (d : PointDerivation f) (i : Option (ULift.{u} (Fin n))) :
    (chartDerivationSliceEquiv S D E ix hs hn hm f d).val.2 i = d ((U).vector i) := by
  rw [chartDerivationSliceEquiv]
  change (adaptedDualLiftEquivSlice P
    ((chartDualLiftEquivAdaptedLift S D E ix hs hn hm f) ((pointDerivationEquivDualLifts f) d))).val.2 i = _
  rw [adaptedDualLiftEquivSlice_vector]
  change (((adaptedNestedChartPointEquiv S D E ix hs hn hm (R := DualNumber R)) (dualPointOfDerivation f d)).vector i).snd = _
  rw [chartAdaptedDerivation_point]
  rfl

/-- Relative derivations identify linearly with the normalized tangent slice. -/
def chartPointDerivationLinearEquivSlice :
    let _ : Algebra C R := f.toRingHom.toAlgebra
    Derivation S C R ≃ₗ[R] AdaptedDirectionSlice P := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let l := chartDerivationSliceEquiv S D E ix hs hn hm f
  refine { toEquiv := l, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        apply Matrix.ext
        intro i j
        change (l (a + b)).val.1.val.1.val i j = (l a).val.1.val.1.val i j + (l b).val.1.val.1.val i j
        simp only [l, chartDerivationSliceEquiv_x]
        rfl
      · apply Subtype.ext
        apply Matrix.ext
        intro i j
        change (l (a + b)).val.1.val.2.val i j = (l a).val.1.val.2.val i j + (l b).val.1.val.2.val i j
        simp only [l, chartDerivationSliceEquiv_y]
        rfl
    · funext i
      change (l (a + b)).val.2 i = (l a).val.2 i + (l b).val.2 i
      simp only [l, chartDerivationSliceEquiv_vector]
      rfl
  · intro r a
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        apply Matrix.ext
        intro i j
        change (l (r • a)).val.1.val.1.val i j = r * (l a).val.1.val.1.val i j
        simp only [l, chartDerivationSliceEquiv_x]
        rfl
      · apply Subtype.ext
        apply Matrix.ext
        intro i j
        change (l (r • a)).val.1.val.2.val i j = r * (l a).val.1.val.2.val i j
        simp only [l, chartDerivationSliceEquiv_y]
        rfl
    · funext i
      change (l (r • a)).val.2 i = r * (l a).val.2 i
      simp only [l, chartDerivationSliceEquiv_vector]
      rfl

/-- A tangent's first matrix entry is the derivation of the entry's universal coefficient. -/
theorem chartPointDerivationLinearEquivSlice_x (d : PointDerivation f) (i j : Option (ULift.{u} (Fin n))) :
    (chartPointDerivationLinearEquivSlice S D E ix hs hn hm f d).val.1.val.1.val i j =
      d ((U).x.val i j) := chartDerivationSliceEquiv_x S D E ix hs hn hm f d i j

theorem chartPointDerivationLinearEquivSlice_y (d : PointDerivation f) (i j : Option (ULift.{u} (Fin n))) :
    (chartPointDerivationLinearEquivSlice S D E ix hs hn hm f d).val.1.val.2.val i j =
      d ((U).y.val i j) := chartDerivationSliceEquiv_y S D E ix hs hn hm f d i j

theorem chartPointDerivationLinearEquivSlice_vector (d : PointDerivation f) (i : Option (ULift.{u} (Fin n))) :
    (chartPointDerivationLinearEquivSlice S D E ix hs hn hm f d).val.2 i =
      d ((U).vector i) := chartDerivationSliceEquiv_vector S D E ix hs hn hm f d i

/-- At any algebra-valued point, the dual of the pulled-back relative
Kähler differential module is the normalized tangent slice. -/
def chartPointKaehlerDualEquivSlice :
    let _ : Algebra C R := f.toRingHom.toAlgebra
    Module.Dual R (R ⊗[C] KaehlerDifferential S C) ≃ₗ[R] AdaptedDirectionSlice P := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let _ : IsScalarTower S C R := IsScalarTower.of_algebraMap_eq (fun s ↦ (f.commutes s).symm)
  let dEquiv : (KaehlerDifferential S C →ₗ[C] R) ≃ₗ[R] Derivation S C R :=
    { toEquiv := (KaehlerDifferential.linearMapEquivDerivation S C).toEquiv
      map_add' := fun d e ↦ Derivation.ext fun x ↦ rfl
      map_smul' := fun a d ↦ Derivation.ext fun x ↦ rfl }
  exact (LinearMap.liftBaseChangeEquiv R).symm.trans
    (dEquiv.trans (chartPointDerivationLinearEquivSlice S D E ix hs hn hm f))

end AtPoint

end QtSelection.Geometry.MonomialChart.Atlas
