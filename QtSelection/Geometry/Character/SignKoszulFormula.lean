import QtSelection.Geometry.Character.KoszulTrace
import QtSelection.Geometry.Character.MacdonaldFormula

/-!
# The weighted sign and exterior trace formula

The Frobenius-coordinate identification of three representations with the
modified Macdonald functions gives the signed alternating exterior trace.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald YoungDiagram

variable {N : ℕ} {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
set_option quotPrecheck false
set_option hygiene false
local notation "D" => Fintype.card α
local notation "E" => Fintype.card β
local notation "sumIndex" => partitionDegreeCongr (Fintype.card_sum (α := α) (β := β))
set_option hygiene true

variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [Module QTField V₁] [Module QTField V₂] [Module QTField V₃]

/-- For a permutation on the labels, combine its sign with the alternating
trace of the two torus-weighted copies of the permutation representation. -/
def signKoszulExteriorTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Equiv.Perm ι) : QTField :=
  (↑(permutationSign (k := QTField) (MonoidHom.id (Equiv.Perm ι)) p) : QTField) *
    (∑ r ∈ Finset.range (Fintype.card (ι ⊕ ι) + 1),
      (-1 : QTField) ^ r * LinearMap.trace QTField (⋀[QTField]^r (ι ⊕ ι → QTField))
        (exteriorPower.map r (permutationCoordinateMap p qParameter tParameter⁻¹)))

theorem signKoszulExteriorTrace_eq_cycleWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Equiv.Perm ι) :
    signKoszulExteriorTrace p = (p.partition.parts.map (koszulCycleWeight qParameter tParameter)).prod :=
  sign_mul_alternating_exteriorTrace_permutation p qParameter tParameter

/-- The sign-projected alternating exterior trace of three representations
with the prescribed Frobenius characteristics. -/
theorem signedExteriorTrace_eq_structureCoeff_of_frobenius (h : D + E ≤ N)
    (lam : (D).Partition) (mu : (E).Partition) (nu : (D + E).Partition)
    (ρ₁ : Representation QTField (Equiv.Perm α) V₁)
    (ρ₂ : Representation QTField (Equiv.Perm β) V₂)
    (ρ₃ : Representation QTField (Equiv.Perm (α ⊕ β)) V₃)
    (h₁ : frobeniusCoefficients (partitionTrace ρ₁) = modifiedMacdonaldCoords (by omega : D ≤ N) lam)
    (h₂ : frobeniusCoefficients (partitionTrace ρ₂) = modifiedMacdonaldCoords (by omega : E ≤ N) mu)
    (h₃ : frobeniusCoefficients (partitionTrace ρ₃) = fun p ↦ modifiedMacdonaldCoords h nu (sumIndex p)) :
    (((Nat.factorial D : QTField) * (Nat.factorial E : QTField))⁻¹) *
      (∑ σ : Equiv.Perm α, ∑ τ : Equiv.Perm β,
        ρ₁.character σ * ρ₂.character τ * ρ₃.character (Equiv.Perm.sumCongr σ τ) *
          signKoszulExteriorTrace (Equiv.Perm.sumCongr σ τ)) =
      (-1 : QTField) ^ (D + E) *
        (tParameter⁻¹) ^ (D + E + diagramNStatistic (ofPartition lam) +
          diagramNStatistic (ofPartition mu) + diagramNStatistic (ofPartition nu)) *
        diagramLowerProduct (ofPartition lam) * diagramLowerProduct (ofPartition mu) *
        diagramUpperProduct (ofPartition nu) *
        stableStructureCoeff (ofPartition lam) (ofPartition mu) (ofPartition nu) := by
  simpa only [partitionTrace_partition, signKoszulExteriorTrace_eq_cycleWeight] using
    weightedBlockAverage_modifiedMacdonald_eq_structureCoeff h lam mu nu
      (partitionTrace ρ₁) (partitionTrace ρ₂) (partitionTrace ρ₃) h₁ h₂ h₃

end QtSelection.Geometry.Character
