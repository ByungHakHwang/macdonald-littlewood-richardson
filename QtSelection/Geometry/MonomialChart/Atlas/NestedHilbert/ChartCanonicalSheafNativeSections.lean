import Mathlib.Tactic.IrreducibleDef
import QtSelection.Geometry.MonomialChart.Atlas.AffineChartExteriorSections
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalSheafProjective

/-!
# The canonical chart isomorphism defined by actual affine sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical NestedCommutator

universe u

set_option quotPrecheck false

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n)

local notation "C" => nestedChartRing S D E
local notation "A" => CommRingCat.of C
local notation "X" => Spec (A)
local notation "j" => nestedChartToGlobal S D E hn (Nat.succ_pos n)
local notation "jPoint" => Spec.map (CommRingCat.ofHom (AlgHom.id S C).toRingHom) ≫ (j)
local notation "π" => nestedHilbertToBase S n (n + 1)
local notation "ὡ" => nestedHilbertCanonicalSheaf S n
local notation "M" => (ὡ).restrict (j)
local notation "p" => (jPoint) ≫ nestedHilbertInclusion S n (n + 1)
local notation "F" => nestedHilbertFirstFamily S n (n + 1) (p)
local notation "G" => nestedHilbertSecondFamily S n (n + 1) (p)
local notation "h" => nestedHilbert_affinePoint_containment S n (jPoint)
local notation "W" => ModuleCat.of C (Module.Dual C (AffineFamily.containmentKernel (F) (G) (h)))
local notation "d" => 2 * (n + 1)

omit [Algebra ℚ S] in
private theorem canonicalNativeExteriorObj_eq :
    (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap S C))).exteriorPower (d) =
      ModuleCat.of C (⋀[C]^(d) (KaehlerDifferential S C)) := by
  let L (a : Algebra S C) : ModuleCat C :=
    letI := a
    ModuleCat.of C (⋀[C]^(d) (KaehlerDifferential S C))
  change L (algebraMap S C).toAlgebra = L inferInstance
  exact congrArg L toAlgebra_algebraMap

/-- On affine chart sections, the native canonical evaluation identifies
the actual exterior cotangent module with the dual of the residual kernel. -/
def nestedCanonicalSheafChartSectionsIso : (moduleSpecΓFunctor (R := A)).obj (M) ≅ (W) :=
  affineModuleGlobalSectionsIso (j) (ὡ) ≪≫
    (affineChartExteriorSectionsIso S (π) (j)
      (nestedChartToGlobal_over_base S D E hn (Nat.succ_pos n)) (d)).symm ≪≫
    eqToIso (canonicalNativeExteriorObj_eq S D E) ≪≫
    (nestedCanonicalSheafChartModuleEquiv S D E hDE ix hs hn).toModuleIso

include hDE ix hs in
private theorem isIso_nestedCanonicalSheafChart_fromTildeΓ : IsIso (M).fromTildeΓ := by
  apply isIso_fromTildeΓ_iff.mpr
  exact ⟨(W), ⟨(nestedCanonicalSheafChartIso S D E hDE ix hs hn).symm⟩⟩

/-- The canonical chart map reconstructed from the native exterior
coordinates on actual affine sections. -/
irreducible_def nestedCanonicalSheafChartIsoOfSections : (M) ≅ tilde (W) :=
  letI := isIso_nestedCanonicalSheafChart_fromTildeΓ S D E hDE ix hs hn
  (asIso (M).fromTildeΓ).symm ≪≫ (tilde.functor (A)).mapIso
    (nestedCanonicalSheafChartSectionsIso S D E hDE ix hs hn)

/-- An associated-module generator corresponds to the restriction of
its actual affine canonical section. -/
theorem nestedCanonicalSheafChartIsoOfSections_inv_toOpen (U : (X).Opens) (z : W) :
    (nestedCanonicalSheafChartIsoOfSections S D E hDE ix hs hn).inv.val.app (op U)
      (tilde.toOpen (W) U z) =
    (M).val.map (homOfLE (le_top : U ≤ ⊤)).op
      ((nestedCanonicalSheafChartSectionsIso S D E hDE ix hs hn).inv z) := by
  let e := nestedCanonicalSheafChartSectionsIso S D E hDE ix hs hn
  let v := (tilde.functor (A)).map e.inv
  let g := (M).fromTildeΓ.val.app (op U)
  let P := (moduleSpecΓFunctor (R := A)).obj (M)
  have hv : v.val.app (op U) (tilde.toOpen (W) U z) = tilde.toOpen P U (e.inv z) :=
    congr($(tilde.toOpen_map_app e.inv U) z)
  have hg : g (tilde.toOpen P U (e.inv z)) = (M).val.map (homOfLE (le_top : U ≤ ⊤)).op (e.inv z) :=
    congr($((M).toOpen_fromTildeΓ_app U) (e.inv z))
  exact (congrArg (fun t : (M) ≅ tilde (W) ↦ t.inv.val.app (op U) (tilde.toOpen (W) U z))
    (nestedCanonicalSheafChartIsoOfSections_def S D E hDE ix hs hn)).trans ((congrArg g hv).trans hg)

end QtSelection.Geometry.MonomialChart.Atlas
