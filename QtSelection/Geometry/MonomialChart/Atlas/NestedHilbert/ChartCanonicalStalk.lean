import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalLocal
import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Constant relative cotangent rank of the nested Hilbert chart
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i, ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n)

local notation "C" => nestedChartRing S D E

include hDE ix hs hn in
/-- The relative cotangent module pulled back to a local algebra has the
same rank as the adapted tangent slice. -/
theorem chartPointKaehler_finrank {R : Type u} [CommRing R] [IsLocalRing R] [Algebra S R]
    (f : AlgHom S (nestedChartRing S D E) R) :
    let _ : Algebra C R := f.toRingHom.toAlgebra
    Module.finrank R (R ⊗[C] KaehlerDifferential S C) = 2 * (n + 1) := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let _ : Algebra.FormallySmooth S C := nestedChart_formallySmooth_of_compatible S hn D E hDE
  let M := R ⊗[C] KaehlerDifferential S C
  let _ : Module.Finite R M := by dsimp [M]; infer_instance
  let _ : Module.Projective R M := by dsimp [M]; infer_instance
  let _ : Module.Free R M := Module.free_of_flat_of_isLocalRing
  let P := adaptedNestedChartPointEquiv S D E ix hs hn (Nat.succ_pos n) (R := R) f
  let H := AdaptedDirectionSlice P
  let e : Module.Dual R M ≃ₗ[R] H :=
    chartPointKaehlerDualEquivSlice S D E ix hs hn (Nat.succ_pos n) f
  have hdual : Module.finrank R (Module.Dual R M) = Module.finrank R M := by
    rw [Module.finrank_eq_card_basis (Module.finBasis R M).dualBasis, Fintype.card_fin]
  calc
    Module.finrank R M = Module.finrank R H := hdual.symm.trans e.finrank_eq
    _ = 2 * Fintype.card (Option (ULift.{u} (Fin n))) := adaptedSlice_finrank P
    _ = 2 * (n + 1) := by simp

include hDE ix hs hn in
private theorem chartAlgebraKaehler_finrank {R : Type u}
    [CommRing R] [IsLocalRing R] [Algebra S R] [Algebra C R] [IsScalarTower S C R] :
    Module.finrank R (R ⊗[C] KaehlerDifferential S C) = 2 * (n + 1) := by
  let f : C →ₐ[S] R := IsScalarTower.toAlgHom S C R
  have h := chartPointKaehler_finrank S D E hDE ix hs hn f
  change (let _ : Algebra C R := (algebraMap C R).toAlgebra
          Module.finrank R (R ⊗[C] KaehlerDifferential S C) = 2 * (n + 1)) at h
  rw [toAlgebra_algebraMap] at h
  exact h

include hDE ix hs hn in
/-- The actual relative Kähler module has rank twice the larger length
at every prime of a compatible nested Hilbert chart. -/
theorem chartKaehler_rankAtStalk (p : PrimeSpectrum C) :
    Module.rankAtStalk (R := C) (KaehlerDifferential S C) p = 2 * (n + 1) := by
  let R := Localization.AtPrime p.asIdeal
  let P := LocalizedModule.mkLinearMap p.asIdeal.primeCompl (KaehlerDifferential S C)
  let e := (IsLocalizedModule.isBaseChange p.asIdeal.primeCompl R P).equiv
  exact e.symm.finrank_eq.trans (chartAlgebraKaehler_finrank S D E hDE ix hs hn (R := R))

end QtSelection.Geometry.MonomialChart.Atlas
