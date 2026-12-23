import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapScalarOnChart

/-!
# The structural ring map on the actual ordered overlap
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1700000

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "A₁" => orderedChartFiberRing K D T
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "p" => orderedNestedFirstToNested K k
local notation "U" => (j).opensRange ⊓ (j').opensRange
local notation "W" => p ⁻¹ᵁ (U)
local notation "σ" => orderedNestedOverlapSectionIso K k D E D' E'
local notation "τ" => nestedChartOverlapSectionIso K (n := k + 1) hn D D' E E'
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra

/-- The actual structural action agrees with the native scalar action
on elements of the common affine section ring. -/
theorem orderedNestedOverlapSectionIso_over_base_apply (x : Γ(N, U)) :
    (σ).hom ((p).app (U) x) = algebraMap T A₁ ((τ).hom x) := by
  let l : T → A₁ := fun t ↦ (σ).hom ((p).app (U) ((τ).inv t))
  let r : T → A₁ := algebraMap T A₁
  have hl₁ : l 1 = 1 := by simp only [l, map_one]
  have hr₁ : r 1 = 1 := map_one (algebraMap T A₁)
  have hlm (x y : T) : l (x * y) = l x * l y := by simp only [l, map_mul]
  have hrm (x y : T) : r (x * y) = r x * r y := map_mul (algebraMap T A₁) x y
  have he : l = r := IsLocalization.ext (Submonoid.powers (nestedChartOverlapDeterminant K D E D' E'))
    l r hl₁ hr₁ hlm hrm (orderedNestedOverlapStructure_baseChartCoefficients K k D E D' E')
  have hx : (τ).inv ((τ).hom x) = x := (τ).hom_inv_id_apply x
  have h := congrArg (fun a : T → A₁ ↦ a ((τ).hom x)) he
  exact (congrArg (fun z ↦ (σ).hom ((p).app (U) z)) hx).symm.trans h

/-- Scalar multiplication on the finite ordered structure direct image
uses the actual common affine coefficient map. -/
theorem orderedNestedOverlapSectionIso_smul (r : Γ(N, U))
    (z : Γ((Scheme.Modules.pushforward p).obj (SheafOfModules.unit (Z).ringCatSheaf), U)) :
    (σ).hom (r • z) = algebraMap T A₁ ((τ).hom r) * (σ).hom z := by
  have hr := orderedNestedOverlapSectionIso_over_base_apply K k D E D' E' r
  let z₀ : Γ(Z, W) := z
  change (σ).hom ((p).app (U) r * z₀) = _
  exact ((σ).hom.hom.map_mul _ _).trans (congrArg (fun y : A₁ ↦ y * (σ).hom z₀) hr)

end QtSelection.Geometry.MonomialChart.Atlas
