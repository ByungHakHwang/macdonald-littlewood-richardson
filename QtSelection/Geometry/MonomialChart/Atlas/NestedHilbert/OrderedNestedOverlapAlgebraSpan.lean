import QtSelection.Geometry.Canonical.AffineChartSectionSpanning
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapAlgebraGenerators

/-!
# Spanning families on the actual ordered overlap algebra
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "p" => orderedNestedFirstToNested K k
local notation "P" => (Scheme.Modules.pushforward p).obj (SheafOfModules.unit (Z).ringCatSheaf)
local notation "j'" => nestedChartToGlobal K D' E' hn hm
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

private theorem orderedChartAlgebra_span_of_basicOpen_eq
    (V : (N).Opens) (hV : V ≤ (j).opensRange) (r : R)
    (hr : (j) ⁻¹ᵁ V = PrimeSpectrum.basicOpen r) :
    Submodule.span Γ(N, V) (Set.range (fun x : A ↦
      (show Γ(P, V) from (Z).presheaf.map (eqToHom (congrArg (fun U ↦ p ⁻¹ᵁ U)
        (orderedOverlapImageEq (j) V hV).symm)).op
          (orderedCanonicalDualChartAlgebraGenerator K k D E ((j) ⁻¹ᵁ V) x)))) = ⊤ := by
  let Y := Spec (CommRingCat.of R)
  let M := ModuleCat.of R A
  let e : tilde M ≅ (P).restrict j := (affinePushforwardUnitIsoTilde R A).symm ≪≫
    (orderedNestedTensorChartPushforwardUnitIso K k D E).symm
  let gen (U : (Y).Opens) (x : A) : Γ(P, (j) ''ᵁ U) :=
    ((P).restrictAppIso j U).hom (orderedCanonicalDualChartAlgebraGenerator K k D E U x)
  let spans (U : (Y).Opens) : Prop := Submodule.span Γ(N, (j) ''ᵁ U) (Set.range (gen U)) = ⊤
  have hs : spans (PrimeSpectrum.basicOpen r) :=
    affineChartSection_span_of_tildeIso j (P) M e r (fun x : M ↦ x)
      (by rw [show Set.range (fun x : M ↦ x) = Set.univ from Set.range_id, Submodule.span_univ])
  exact Canonical.span_map_eqToHom_eq_top (P) (orderedOverlapImageEq (j) V hV) _ (hr.symm ▸ hs)

variable (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))

local notation "V" => (j).opensRange ⊓ (j').opensRange

/-- The first-chart algebra generators span all sections of the actual
finite structure direct image over the intersection. -/
theorem orderedNestedOverlapAlgebraGenerator_first_span :
    Submodule.span Γ(N, V) (Set.range (orderedNestedOverlapAlgebraGenerator_first K k D E D' E')) = ⊤ := by
  have h : (j) ⁻¹ᵁ (V) = PrimeSpectrum.basicOpen (nestedChartOverlapDeterminant K D E D' E') := by
    rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_opensRange, top_inf_eq,
      nestedChart_preimage_opensRange]
  exact orderedChartAlgebra_span_of_basicOpen_eq K k D E (V) inf_le_left _ h

/-- The second-chart algebra generators also span all sections of the actual
finite structure direct image over the intersection. -/
theorem orderedNestedOverlapAlgebraGenerator_second_span :
    Submodule.span Γ(N, V) (Set.range (orderedNestedOverlapAlgebraGenerator_second K k D E D' E')) = ⊤ := by
  have h : (j') ⁻¹ᵁ (V) = PrimeSpectrum.basicOpen (nestedChartOverlapDeterminant K D' E' D E) := by
    rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_opensRange, inf_top_eq,
      nestedChart_preimage_opensRange]
  exact orderedChartAlgebra_span_of_basicOpen_eq K k D' E' (V) inf_le_right _ h

end QtSelection.Geometry.MonomialChart.Atlas
