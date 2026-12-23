import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualNativeOverlapCriterion
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapPureDeterminantSpan

/-!
# The overlap criterion on pure determinant tensors
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character QuadraticChart

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1800000

private abbrev nativePureOverlapIndex (_K : Type u) (k : ℕ) := CompatibleNestedFerrersPair.{u} (k + 1)

set_option hygiene false
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "p" => orderedNestedFirstToNested K k
local notation "E" => (Scheme.Modules.pushforward p).obj (SheafOfModules.unit (Z).ringCatSheaf)
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "U" => orderedCanonicalDualChartOpen K k
local notation "V[" i "," j "]" => (U) i ⊓ (U) j
local notation "R[" i "]" => nestedChartRing K (i).val.1 (i).val.2
local notation "A[" i "]" => nestedOrderedChartTensorRing K (i).val.1 (i).val.2
local notation "Q₂[" i "]" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  (orderedNestedTensorChartBasePoint K k (i).val.1 (i).val.2 ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "H[" i "]" => ModuleCat.of (R[i])
  (Module.Dual (R[i]) (⋀[R[i]]^((k + 1) + 1) (MvPolynomial PlaneVar (R[i]) ⧸ (Q₂[i]).ideal)))
local notation "g₁[" i "," j "]" => orderedNestedOverlapDeterminantGenerator_first K k (i).val.1 (i).val.2 (j).val.1 (j).val.2
local notation "g₂[" i "," j "]" => orderedNestedOverlapDeterminantGenerator_second K k (i).val.1 (i).val.2 (j).val.1 (j).val.2
local notation "a₁[" i "," j "]" => orderedNestedOverlapAlgebraGenerator_first K k (i).val.1 (i).val.2 (j).val.1 (j).val.2
local notation "a₂[" i "," j "]" => orderedNestedOverlapAlgebraGenerator_second K k (i).val.1 (i).val.2 (j).val.1 (j).val.2
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  (k : ℕ) [Flat (isospectralToHilbert K (Nat.succ_pos k))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

local notation "I" => nativePureOverlapIndex K k

/-- For the native overlap criterion it suffices to check pure tensors
in the determinant variable of each chart. -/
theorem OrderedCanonicalDualNormalizedInverseIntersectionAgreement.of_native_pure_generators
    (B : ∀ i j : I, Γ(G, V[i,j]) →ₗ[Γ(N, V[i,j])] Γ(E, V[i,j]) →ₗ[Γ(N, V[i,j])] Γ(ω, V[i,j]))
    (h₁ : ∀ (i j : I) a ℓ x, orderedCanonicalDualNormalizedInverseOpenEvaluation K k hSocle i
        (inf_le_left : V[i,j] ≤ (U) i) ((g₁[i,j]) (a ⊗ₜ[R[i]] ℓ)) ((a₁[i,j]) x) =
      B i j ((g₁[i,j]) (a ⊗ₜ[R[i]] ℓ)) ((a₁[i,j]) x))
    (h₂ : ∀ (i j : I) a ℓ x, orderedCanonicalDualNormalizedInverseOpenEvaluation K k hSocle j
        (inf_le_right : V[i,j] ≤ (U) j) ((g₂[i,j]) (a ⊗ₜ[R[j]] ℓ)) ((a₂[i,j]) x) =
      B i j ((g₂[i,j]) (a ⊗ₜ[R[j]] ℓ)) ((a₂[i,j]) x)) :
    OrderedCanonicalDualNormalizedInverseIntersectionAgreement K k hSocle :=
  OrderedCanonicalDualNormalizedInverseIntersectionAgreement.of_common_evaluation K k hSocle B
    (fun i j (z : A[i] × H[i]) ↦ (g₁[i,j]) (z.1 ⊗ₜ[R[i]] z.2))
    (fun i j (z : A[j] × H[j]) ↦ (g₂[i,j]) (z.1 ⊗ₜ[R[j]] z.2))
    (fun i j ↦ a₁[i,j]) (fun i j ↦ a₂[i,j])
    (fun i j ↦ orderedNestedOverlapDeterminantGenerator_first_span_tmul K k i.val.1 i.val.2 j.val.1 j.val.2)
    (fun i j ↦ orderedNestedOverlapDeterminantGenerator_second_span_tmul K k i.val.1 i.val.2 j.val.1 j.val.2)
    (fun i j ↦ orderedNestedOverlapAlgebraGenerator_first_span K k i.val.1 i.val.2 j.val.1 j.val.2)
    (fun i j ↦ orderedNestedOverlapAlgebraGenerator_second_span K k i.val.1 i.val.2 j.val.1 j.val.2)
    (fun i j z x ↦ h₁ i j z.1 z.2 x) (fun i j z x ↦ h₂ i j z.1 z.2 x)

end QtSelection.Geometry.MonomialChart.Atlas
