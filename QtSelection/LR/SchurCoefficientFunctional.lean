import QtSelection.LR.Schur
import QtSelection.Macdonald.PowerSumPairing.Orthogonality

/-!
# Extracting a Schur coefficient in an auxiliary alphabet
-/

noncomputable section

open MvPolynomial TauCeti

namespace QtSelection.LR

variable (K : Type*) [Field K] (N d : ℕ)

/-- In an alphabet of at least (d) variables, a Schur coordinate of
degree (d) extends to a linear functional on the polynomial ring. -/
theorem exists_schurCoefficientFunctional (hd : d ≤ N) (μ : d.Partition) :
    ∃ f : MvPolynomial (Fin N) K →ₗ[K] K,
      ∀ ν : d.Partition, f (schurPoly (Fin N) K ν) = if ν = μ then 1 else 0 := by
  classical
  let idx (ν : d.Partition) : {p : d.Partition // p.parts.card ≤ Fintype.card (Fin N)} :=
    ⟨ν, by simpa only [Fintype.card_fin] using
      (Macdonald.partition_parts_card_le_degree ν).trans hd⟩
  let b := schurPolyBasis (Fin N) K d
  let c := (Finsupp.lapply (idx μ)).comp b.repr.toLinearMap
  obtain ⟨f, hf⟩ := c.exists_extend
  refine ⟨f, fun ν ↦ ?_⟩
  have h := DFunLike.congr_fun hf (b (idx ν))
  change f (b (idx ν)).val = b.repr (b (idx ν)) (idx μ) at h
  rw [coe_schurPolyBasis, Module.Basis.repr_self, Finsupp.single_apply] at h
  change f (schurPoly (Fin N) K ν) = _ at h
  by_cases hν : ν = μ
  · subst ν
    simpa only [ite_eq_left rfl] using h
  · have hIdx : idx ν ≠ idx μ := fun h' ↦ hν (congrArg Subtype.val h')
    simpa only [ite_eq_right hν, ite_eq_right hIdx] using h

/-- An auxiliary Schur coordinate extracts the Littlewood–Richardson
coefficient of a product in its matching total degree. -/
theorem schurCoefficientFunctional_mul
    (μ : d.Partition) (f : MvPolynomial (Fin N) K →ₗ[K] K)
    (hf : ∀ ν : d.Partition, f (schurPoly (Fin N) K ν) = if ν = μ then 1 else 0)
    (a b : ℕ) (h : a + b = d) (lam : a.Partition) (ν : b.Partition) :
    f (schurPoly (Fin N) K lam * schurPoly (Fin N) K ν) =
      (coefficient (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition ν)
        (YoungDiagram.ofPartition μ) : K) := by
  classical
  subst d
  rw [schurPoly_mul_eq_sum, map_sum, Finset.sum_eq_single μ]
  · rw [map_nsmul, hf, ite_eq_left rfl, nsmul_eq_mul, mul_one]
  · intro p _ hp
    rw [map_nsmul, hf, ite_eq_right hp, nsmul_zero]
  · intro hμ
    exact (hμ (Finset.mem_univ _)).elim

end QtSelection.LR
