import QtSelection.Geometry.Character.ModifiedPlethysticSwap
import QtSelection.Geometry.Character.MonomialNormalization
import QtSelection.Geometry.Character.SchurOmegaSupport

/-!
# The dominance characterization of the modified Macdonald character

Two upper Schur support conditions, after the horizontal and inverse
vertical plethystic twists, characterize the normalized modified Macdonald
coordinates. For the actual monomial isospectral fibre this reduces the
comparison to the two geometric support conditions.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald MonomialChart.Atlas YoungDiagram
open scoped TauCeti.DominanceOrder

variable {N d : ℕ}

private theorem classicalOmega_mem_lowerMonomialSpan_iff (h : d ≤ N) (p : d.Partition)
    (x : TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d) :
    classicalOmega h x ∈ Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iic p.conjugate) ↔
      x ∈ upperSchurSpan h p :=
  signedPowerSumMap_mem_lowerMonomialSpan_iff h (classicalOmega h)
    (classicalOmega_basis h) p x

/-- A normalized family of power-sum coordinates is the modified Macdonald
character if its two plethystic twists satisfy the Schur dominance bounds. -/
theorem eq_modifiedMacdonaldCoords_of_schurSupport (h : d ≤ N) (p : d.Partition)
    (a : d.Partition → QTField) (ha : ∑ r, a r = 1)
    (hq : plethysticMultiplyVector N qParameter a ∈ upperSchurSpan h p)
    (ht : plethysticMultiplyVector N tParameter⁻¹ a ∈ upperSchurSpan h p.conjugate) :
    a = modifiedMacdonaldCoords h p := by
  have hq' := (classicalOmega_mem_lowerMonomialSpan_iff h p _).mpr hq
  rw [← genericOmega_plethysticMultiplyVector_t] at hq'
  have ht' := (classicalOmega_mem_lowerMonomialSpan_iff h p.conjugate _).mpr ht
  rw [classicalOmega_plethysticMultiplyVector_t_inv, Nat.Partition.conjugate_conjugate] at ht'
  have hscalar : (-tParameter⁻¹ : QTField) ^ d ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero tParameter_ne_zero))
  have hraw := Submodule.smul_mem _ (((-tParameter⁻¹ : QTField) ^ d)⁻¹) ht'
  rw [smul_smul, inv_mul_cancel₀ hscalar, one_smul] at hraw
  exact eq_modifiedMacdonaldCoords_of_two_lower_spans h p a ha hraw hq'

local instance : Infinite QTField :=
  Infinite.of_injective (algebraMap ℚ QTField) (algebraMap ℚ QTField).injective

/-- The general geometric character comparison follows from the two Schur
dominance bounds on the Frobenius characteristic of the actual fibre. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_schurSupport
    (μ : YoungDiagram) (hμ : 0 < μ.card) (hN : μ.card ≤ N)
    (hq : plethysticMultiplyVector N qParameter
        (monomialIsospectralFiberFrobeniusCoordinates QTField μ hμ qParameter tParameter⁻¹) ∈
      upperSchurSpan hN (μ.toPartition rfl))
    (ht : plethysticMultiplyVector N tParameter⁻¹
        (monomialIsospectralFiberFrobeniusCoordinates QTField μ hμ qParameter tParameter⁻¹) ∈
      upperSchurSpan hN (μ.toPartition rfl).conjugate) :
    monomialIsospectralFiberFrobeniusCoordinates QTField μ hμ qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords hN (μ.toPartition rfl) :=
  eq_modifiedMacdonaldCoords_of_schurSupport hN (μ.toPartition rfl) _
    (sum_monomialIsospectralFiberFrobeniusCoordinates_eq_one QTField μ hμ _ _) hq ht

end QtSelection.Geometry.Character
