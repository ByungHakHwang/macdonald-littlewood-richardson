import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualNormalizedGluing

/-!
# Comparing inverse chart evaluations through a common pairing
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character

universe u v₁ v₂ w₁ w₂

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private abbrev orderedCommonEvaluationChartIndex (_K : Type u) (k : ℕ) := CompatibleNestedFerrersPair.{u} (k + 1)

set_option hygiene false
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "p" => orderedNestedFirstToNested K k
local notation "O" => (SheafOfModules.unit (Z).ringCatSheaf : (Z).Modules)
local notation "E" => (Scheme.Modules.pushforward p).obj (O)
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "F" => schemeModuleDualTensorInternalHomMap (E) (ω)
local notation "U" => orderedCanonicalDualChartOpen K k
local notation "e" => orderedCanonicalDualNormalizedChartOpenIso K k hSocle
local notation "V[" i "," j "]" => (U) i ⊓ (U) j
local notation "Pairing[" V "]" => Γ(G, V) →ₗ[Γ(N, V)] Γ(E, V) →ₗ[Γ(N, V)] Γ(ω, V)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  (k : ℕ) [Flat (isospectralToHilbert K (Nat.succ_pos k))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

local notation "I" => orderedCommonEvaluationChartIndex K k

/-- Evaluation of the normalized inverse on a subopen is bilinear in the
determinant section and the section of the finite algebra. -/
def orderedCanonicalDualNormalizedInverseOpenEvaluation (i : I) {V : (N).Opens}
    (hi : V ≤ (U) i) : Pairing[V] :=
  (schemeModuleInternalHomSectionEval (E) (ω) V).comp
    (((F).val.app (op V)).hom.comp (moduleMorphismOnOpen ((U) i) ((e) i).inv hi).hom)

@[simp]
theorem orderedCanonicalDualNormalizedInverseOpenEvaluation_apply (i : I) {V : (N).Opens}
    (hi : V ≤ (U) i) (z : Γ(G, V)) (x : Γ(E, V)) :
    orderedCanonicalDualNormalizedInverseOpenEvaluation K k hSocle i hi z x =
      schemeModuleInternalHomSectionEval (E) (ω) V
        ((F).app V (moduleMorphismOnOpen ((U) i) ((e) i).inv hi z)) x := rfl

/-- On an intersection, each inverse may be evaluated in its own chart's
spanning families, provided the values agree with one common pairing. -/
theorem OrderedCanonicalDualNormalizedInverseIntersectionAgreement.of_common_evaluation
    {ι₁ : I → I → Sort v₁} {ι₂ : I → I → Sort v₂} {κ₁ : I → I → Sort w₁} {κ₂ : I → I → Sort w₂}
    (B : ∀ i j : I, Pairing[V[i,j]])
    (g₁ : ∀ i j, ι₁ i j → Γ(G, V[i,j])) (g₂ : ∀ i j, ι₂ i j → Γ(G, V[i,j]))
    (a₁ : ∀ i j, κ₁ i j → Γ(E, V[i,j])) (a₂ : ∀ i j, κ₂ i j → Γ(E, V[i,j]))
    (hg₁ : ∀ i j, Submodule.span Γ(N, V[i,j]) (Set.range (g₁ i j)) = ⊤)
    (hg₂ : ∀ i j, Submodule.span Γ(N, V[i,j]) (Set.range (g₂ i j)) = ⊤)
    (ha₁ : ∀ i j, Submodule.span Γ(N, V[i,j]) (Set.range (a₁ i j)) = ⊤)
    (ha₂ : ∀ i j, Submodule.span Γ(N, V[i,j]) (Set.range (a₂ i j)) = ⊤)
    (h₁ : ∀ i j s t, orderedCanonicalDualNormalizedInverseOpenEvaluation K k hSocle i
        (inf_le_left : V[i,j] ≤ (U) i) (g₁ i j s) (a₁ i j t) = B i j (g₁ i j s) (a₁ i j t))
    (h₂ : ∀ i j s t, orderedCanonicalDualNormalizedInverseOpenEvaluation K k hSocle j
        (inf_le_right : V[i,j] ≤ (U) j) (g₂ i j s) (a₂ i j t) = B i j (g₂ i j s) (a₂ i j t)) :
    OrderedCanonicalDualNormalizedInverseIntersectionAgreement K k hSocle := by
  intro i j z x
  let L := orderedCanonicalDualNormalizedInverseOpenEvaluation K k hSocle i (inf_le_left : V[i,j] ≤ (U) i)
  let R := orderedCanonicalDualNormalizedInverseOpenEvaluation K k hSocle j (inf_le_right : V[i,j] ≤ (U) j)
  have hL : L = B i j := LinearMap.ext_on_range (hg₁ i j) fun s ↦ LinearMap.ext_on_range (ha₁ i j) (h₁ i j s)
  have hR : R = B i j := LinearMap.ext_on_range (hg₂ i j) fun s ↦ LinearMap.ext_on_range (ha₂ i j) (h₂ i j s)
  exact congrArg (fun f : Pairing[V[i,j]] ↦ f z x) (hL.trans hR.symm)

end QtSelection.Geometry.MonomialChart.Atlas
