import Mathlib.LinearAlgebra.Prod

/-!
# Equations for a rectangular corank-one row condition

After choosing an invertible square block of all but one column, a
nonzero kernel is equivalent to vanishing of the remaining Schur
complement column. When it vanishes the kernel is a specified graph line.
-/

namespace QtSelection.LR.Horn

variable {k E F H : Type*} [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
  [AddCommGroup H] [Module k H]

/-- The block map with a one-dimensional last column. -/
def corankOneBlockMap (A : E ≃ₗ[k] F) (b : k →ₗ[k] F) (c : E →ₗ[k] H) (d : k →ₗ[k] H) :
    E × k →ₗ[k] F × H :=
  (A.toLinearMap.comp (LinearMap.fst k E k) + b.comp (LinearMap.snd k E k)).prod
    (c.comp (LinearMap.fst k E k) + d.comp (LinearMap.snd k E k))

/-- The residual last column after elimination of the invertible block. -/
def corankOneResidual (A : E ≃ₗ[k] F) (b : k →ₗ[k] F) (c : E →ₗ[k] H) (d : k →ₗ[k] H) : k →ₗ[k] H :=
  d - c.comp (A.symm.toLinearMap.comp b)

theorem mem_ker_corankOneBlockMap_iff (A : E ≃ₗ[k] F) (b : k →ₗ[k] F) (c : E →ₗ[k] H) (d : k →ₗ[k] H)
    (x : E) (t : k) : (x,t) ∈ LinearMap.ker (corankOneBlockMap A b c d) ↔
      x = -A.symm (b t) ∧ corankOneResidual A b c d t = 0 := by
  rw [LinearMap.mem_ker]
  change (A x + b t, c x + d t) = (0,0) ↔ x = -A.symm (b t) ∧ d t - c (A.symm (b t)) = 0
  rw [Prod.mk.injEq]
  have hEliminate : A x + b t = 0 ↔ x = -A.symm (b t) := by
    rw [add_eq_zero_iff_eq_neg]
    have h : A (-A.symm (b t)) = -b t := by rw [map_neg, A.apply_symm_apply]
    rw [← h, A.injective.eq_iff]
  rw [hEliminate]
  apply and_congr_right
  intro hx
  rw [hx, map_neg, add_comm, sub_eq_add_neg]

private theorem corankOneResidual_apply (R : k →ₗ[k] H) (t : k) : R t = t • R 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

/-- A nonzero kernel is exactly the vanishing of the residual column. -/
theorem ker_corankOneBlockMap_ne_bot_iff
    (A : E ≃ₗ[k] F) (b : k →ₗ[k] F) (c : E →ₗ[k] H) (d : k →ₗ[k] H) :
    LinearMap.ker (corankOneBlockMap A b c d) ≠ ⊥ ↔ corankOneResidual A b c d 1 = 0 := by
  constructor
  · intro h
    by_contra hR
    apply h
    apply eq_bot_iff.mpr
    rintro ⟨x,t⟩ hXT
    obtain ⟨hx, ht⟩ := (mem_ker_corankOneBlockMap_iff A b c d x t).mp hXT
    rw [corankOneResidual_apply, smul_eq_zero] at ht
    obtain rfl := ht.resolve_right hR
    rw [map_zero, map_zero, neg_zero] at hx
    subst x
    exact Submodule.zero_mem _
  · intro hR hBot
    have hX := (mem_ker_corankOneBlockMap_iff A b c d (-A.symm (b 1)) 1).mpr ⟨rfl, hR⟩
    rw [hBot, Submodule.mem_bot] at hX
    exact one_ne_zero (congrArg Prod.snd hX)

end QtSelection.LR.Horn
