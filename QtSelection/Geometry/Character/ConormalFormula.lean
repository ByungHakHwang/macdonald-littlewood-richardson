import QtSelection.Geometry.Character.SignKoszulFormula
import QtSelection.Geometry.Replication.Exponents
import QtSelection.Macdonald.EulerNormalization.ConormalProduct

/-!
# The Euler hook formula from a conormal character

The lower ranks of the tangent subspace determine the signed hook table. A
conormal Euler character with these ranks gives the LR value and the actual
stable Macdonald coefficient. The bridge also accepts the Frobenius-coordinate
hypotheses for the sign-projected Koszul trace.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald QtSelection.Geometry.Replication YoungDiagram

/-- The conormal product with the multiplicities of a split Lagrangian tangent
space. The product has one factor for each of the two dual weights of a hook. -/
def tangentConormalEulerProduct (k : Type*) [Field k] (T : DiagramTriple)
    (V : Submodule k (DiagramTangentFamily k T.diagram)) : QTField :=
  conormalEulerProduct (ambientHooks T.diagram)
    (fun h => hookMultiplicity T.left h.1 h.2 + hookMultiplicity T.right h.1 h.2 +
      hookMultiplicity T.output h.1 h.2)
    (fun h => lowerHookSectorRank k T.diagram V h.1 h.2)

/-- Once the normalized Macdonald character equals the conormal character up
to a signed Laurent monomial, the stable coefficient is the Euler hook product. -/
theorem stableStructureCoeff_eq_eulerHookProduct_of_conormal_character (k : Type*) [Field k]
    (T : DiagramTriple) (V : Submodule k (DiagramTangentFamily k T.diagram))
    (s : ℚ) (u v : ℤ) (hs : s = 1 ∨ s = -1)
    (hChar : diagramLowerProduct T.left * diagramLowerProduct T.right *
        diagramUpperProduct T.output * stableStructureCoeff T.left T.right T.output =
      (algebraMap ℚ QTField s * qParameter ^ u * tParameter ^ v) *
        tangentConormalEulerProduct k T V) :
    LR.coefficient T.left T.right T.output = 1 ∧
      stableStructureCoeff T.left T.right T.output = hookProduct (eulerHookTable k T.diagram V) := by
  refine stableStructureCoeff_hookProduct_of_conormal_character T.left T.right T.output
    (ambientHooks T.diagram) (fun h => lowerHookSectorRank k T.diagram V h.1 h.2)
    (eulerHookTable k T.diagram V)
    (fun _ hc => hook_mem_ambientHooks T.diagram .left hc)
    (fun _ hc => hook_mem_ambientHooks T.diagram .right hc)
    (fun _ hc => hook_mem_ambientHooks T.diagram .output hc)
    (eulerHookTable_support_subset k T.diagram V) ?_
    (fun h _ => lowerHookSectorRank_le k T.diagram V h.1 h.2) s u v hs hChar
  rintro ⟨a, l⟩ _
  rw [eulerHookTable_apply, eulerHookExponent, Nat.cast_add, sub_sub]
  rfl

section Frobenius

variable {N : ℕ} {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
set_option quotPrecheck false
set_option hygiene false
local notation "D" => Fintype.card α
local notation "E" => Fintype.card β
local notation "sumIndex" => partitionDegreeCongr (Fintype.card_sum (α := α) (β := β))
local notation "diagrams[" lam ", " mu ", " nu "]" =>
  DiagramTriple.mk (ofPartition lam) (ofPartition mu) (ofPartition nu)
set_option hygiene true

variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [Module QTField V₁] [Module QTField V₂] [Module QTField V₃]

/-- The Frobenius-coordinate form of the Euler proposition. The conormal
identification relates the sign-projected exterior trace to the tangent
character, including the sign-line monomial. -/
theorem stableStructureCoeff_eq_eulerHookProduct_of_frobenius (k : Type*) [Field k]
    (h : D + E ≤ N) (lam : (D).Partition) (mu : (E).Partition) (nu : (D + E).Partition)
    (V : Submodule k (DiagramTangentFamily k diagrams[lam, mu, nu].diagram))
    (ρ₁ : Representation QTField (Equiv.Perm α) V₁)
    (ρ₂ : Representation QTField (Equiv.Perm β) V₂)
    (ρ₃ : Representation QTField (Equiv.Perm (α ⊕ β)) V₃)
    (h₁ : frobeniusCoefficients (partitionTrace ρ₁) = modifiedMacdonaldCoords (by omega : D ≤ N) lam)
    (h₂ : frobeniusCoefficients (partitionTrace ρ₂) = modifiedMacdonaldCoords (by omega : E ≤ N) mu)
    (h₃ : frobeniusCoefficients (partitionTrace ρ₃) = fun p ↦ modifiedMacdonaldCoords h nu (sumIndex p))
    (s : ℚ) (u v : ℤ) (hs : s = 1 ∨ s = -1)
    (hConormal : (((Nat.factorial D : QTField) * (Nat.factorial E : QTField))⁻¹) *
        (∑ σ : Equiv.Perm α, ∑ τ : Equiv.Perm β,
          ρ₁.character σ * ρ₂.character τ * ρ₃.character (Equiv.Perm.sumCongr σ τ) *
            signKoszulExteriorTrace (Equiv.Perm.sumCongr σ τ)) =
      (algebraMap ℚ QTField s * qParameter ^ u * tParameter ^ v) *
        tangentConormalEulerProduct k diagrams[lam, mu, nu] V) :
    LR.coefficient (ofPartition lam) (ofPartition mu) (ofPartition nu) = 1 ∧
      stableStructureCoeff (ofPartition lam) (ofPartition mu) (ofPartition nu) =
        hookProduct (eulerHookTable k diagrams[lam, mu, nu].diagram V) := by
  let n : ℕ := D + E
  let r : ℕ := n + diagramNStatistic (ofPartition lam) + diagramNStatistic (ofPartition mu) +
    diagramNStatistic (ofPartition nu)
  let normalizedCoefficient : QTField := diagramLowerProduct (ofPartition lam) * diagramLowerProduct (ofPartition mu) *
    diagramUpperProduct (ofPartition nu) *
    stableStructureCoeff (ofPartition lam) (ofPartition mu) (ofPartition nu)
  let conormalProduct : QTField := tangentConormalEulerProduct k diagrams[lam, mu, nu] V
  let s' : ℚ := (-1 : ℚ) ^ n * s
  have hs' : s' = 1 ∨ s' = -1 := by
    rcases neg_one_pow_eq_or ℚ n with hsign | hsign <;> rcases hs with hs | hs <;>
      simp [s', hsign, hs]
  refine stableStructureCoeff_eq_eulerHookProduct_of_conormal_character
    k diagrams[lam, mu, nu] V s' u (v + (r : ℤ)) hs' ?_
  change normalizedCoefficient = (algebraMap ℚ QTField s' * qParameter ^ u * tParameter ^ (v + (r : ℤ))) * conormalProduct
  have hExact := signedExteriorTrace_eq_structureCoeff_of_frobenius h lam mu nu ρ₁ ρ₂ ρ₃ h₁ h₂ h₃
  have hChar : ((-1 : QTField) ^ n * (tParameter⁻¹) ^ r) * normalizedCoefficient =
      (algebraMap ℚ QTField s * qParameter ^ u * tParameter ^ v) * conormalProduct := by
    refine Eq.trans ?_ (hExact.symm.trans hConormal)
    dsimp only [normalizedCoefficient, n, r]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero r (inv_ne_zero tParameter_ne_zero)))
  rw [hChar]
  have hSign : (-1 : QTField) ^ n * (-1 : QTField) ^ n = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hT : (tParameter⁻¹) ^ r * tParameter ^ r = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ tParameter_ne_zero, one_pow]
  simp only [s', map_mul, map_pow, map_neg, map_one, zpow_add₀ tParameter_ne_zero, zpow_natCast]
  calc
    _ = ((-1 : QTField) ^ n * (-1 : QTField) ^ n) *
        ((tParameter⁻¹) ^ r * tParameter ^ r) *
        ((algebraMap ℚ QTField s * qParameter ^ u * tParameter ^ v) * conormalProduct) := by
      rw [hSign, hT, one_mul, one_mul]
    _ = _ := by ring

end Frobenius

end QtSelection.Geometry.Character
