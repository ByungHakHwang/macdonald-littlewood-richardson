import QtSelection.Geometry.Canonical.AffineStructurePushforwardScalarExtension
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedAffineCoefficientGeneration

/-!
# Ordered coefficient equivariance on localized nested charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open QtSelection.Geometry.Canonical

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private theorem appLE_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)

local notation "X" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "a" => orderedNestedFirstToNested K k
local notation "O" => orderedPointSpace K (k + 1)
local notation "o" => orderedNestedFirstToSmall K k ≫ isospectralToOrderedPoints K (Nat.succ_pos k)
local notation "p₀" => nestedHilbertToBase K (k + 1) ((k + 1) + 1)
local notation "p₁" => orderedPointToBase K (k + 1)

variable {X' Y' : Scheme.{u}} {j : X' ⟶ nestedHilbertScheme K (k + 1) ((k + 1) + 1)}
  {q : Y' ⟶ X'} {g : Y' ⟶ orderedNestedFirstScheme K k}
  (H : IsPullback g q (orderedNestedFirstToNested K k) j)
  (U : (nestedHilbertScheme K (k + 1) ((k + 1) + 1)).Opens)
  (hU : IsAffineOpen U) (hU' : IsAffineOpen (j ⁻¹ᵁ U))

local notation "W" => j ⁻¹ᵁ U
local notation "V" => a ⁻¹ᵁ U
local notation "V'" => q ⁻¹ᵁ (W)
local notation "S" => Γ(X', W)
local notation "B" => Γ(Y', V')

local instance orderedNestedLocalizedSectionAlgebra : Algebra S B := (q.app W).hom.toAlgebra

variable {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
  [Module Γ(X', j ⁻¹ᵁ U) M] [Module Γ(X', j ⁻¹ᵁ U) N]
  [Module Γ(Y', q ⁻¹ᵁ (j ⁻¹ᵁ U)) M] [Module Γ(Y', q ⁻¹ᵁ (j ⁻¹ᵁ U)) N]
  [IsScalarTower Γ(X', j ⁻¹ᵁ U) Γ(Y', q ⁻¹ᵁ (j ⁻¹ᵁ U)) M]
  [IsScalarTower Γ(X', j ⁻¹ᵁ U) Γ(Y', q ⁻¹ᵁ (j ⁻¹ᵁ U)) N]

include H hU hU'

/-- On a base-changed affine chart, ordinary base linearity and
commutation with the inherited global ordered functions imply linearity
for every coefficient of the new ordered preimage. -/
theorem orderedNestedLocalizedScalar_intertwines (f : M →ₗ[S] N)
    (hf : ∀ (b : Γ(Z, ⊤)) (x : M),
      f (Y'.presheaf.map (V').leTop.op (g.appTop b) • x) =
        Y'.presheaf.map (V').leTop.op (g.appTop b) • f x)
    (b : B) (x : M) : f (b • x) = b • f x := by
  apply structurePushforwardSectionBaseChange_intertwines H U hU hU' f _ b x
  intro c m
  let _ := (affineBaseSectionRingHom (p₀) (op U)).toAlgebra
  let _ := (affineBaseSectionRingHom (p₁) (op (⊤ : (O).Opens))).toAlgebra
  have hV : V' ≤ g ⁻¹ᵁ (V) := by
    change (q ≫ j) ⁻¹ᵁ U ≤ (g ≫ a) ⁻¹ᵁ U
    rw [H.w]
  let d := orderedNestedAffineCoefficientMap K k U
  let l := g.appLE V V' hV
  have hBase : (a).app U ≫ l = j.app U ≫ q.app (W) := by
    calc
      (a).app U ≫ l = (g ≫ (a)).appLE U V' hV :=
        (Scheme.Hom.comp_appLE g (a) U V' hV).symm
      _ = (q ≫ j).appLE U V' le_rfl := appLE_eq_of_eq H.w U V' hV le_rfl
      _ = j.app U ≫ q.app (W) := by
        rw [Scheme.Hom.comp_appLE, Scheme.Hom.appLE_eq_app]
  have hRes : (Z).presheaf.map (V).leTop.op ≫ l = g.appTop ≫ Y'.presheaf.map (V').leTop.op := by
    change (Z).presheaf.map (V).leTop.op ≫ g.appLE V V' hV = _
    rw [Scheme.Hom.map_appLE]
    rfl
  obtain ⟨z, rfl⟩ := orderedNestedAffineCoefficientMap_surjective K k U hU c
  change f (l (d z) • m) = l (d z) • f m
  induction z using TensorProduct.inductionOn with
  | tmul r c =>
    have h₁ : l ((a).app U r) = algebraMap S B (j.app U r) :=
      congrArg (fun t : Γ((X), U) ⟶ Γ(Y', V') ↦ t r) hBase
    have h₂ : l ((Z).presheaf.map (V).leTop.op ((o).appTop c)) =
        Y'.presheaf.map (V').leTop.op (g.appTop ((o).appTop c)) :=
      congrArg (fun t : Γ(Z, ⊤) ⟶ Γ(Y', V') ↦ t ((o).appTop c)) hRes
    change f (l (orderedNestedAffineCoefficientMap K k U (r ⊗ₜ[K] c)) • m) = _
    rw [orderedNestedAffineCoefficientMap_tmul, map_mul, h₁, h₂]
    simpa only [mul_smul, IsScalarTower.algebraMap_smul, LinearMap.map_smul] using
      congrArg (fun t : N ↦ j.app U r • t) (hf ((o).appTop c) m)
  | add t s ht hs => simp only [map_add, add_smul, ht, hs]

end QtSelection.Geometry.MonomialChart.Atlas
