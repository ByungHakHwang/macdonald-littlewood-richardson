module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Reading a diagonal pairing from a kernel

A sum of tensor products of dual bases is the identity kernel. If the same
tensor has a diagonal expression with equally many summands, contracting
the left factor first proves that those vectors form a basis and then
identifies their pairings.
-/

@[expose] public section

namespace QtSelection.Macdonald

open scoped TensorProduct

variable {ι K V : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V]

private noncomputable def contractKernel (B : LinearMap.BilinForm K V) (x : V) :
    V ⊗[K] V →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap.comp (TensorProduct.map (B.flip x) LinearMap.id)

@[simp] private theorem contractKernel_tmul (B : LinearMap.BilinForm K V) (x a b : V) :
    contractKernel B x (a ⊗ₜ[K] b) = B a x • b := by
  simp [contractKernel]

omit [Fintype ι] in
private theorem pairing_eq_coord_of_dual
    (B : LinearMap.BilinForm K V) (g m : Module.Basis ι K V)
    (hdual : ∀ i j, B (g i) (m j) = if i = j then 1 else 0) (i : ι) (x : V) :
    B (g i) x = m.repr x i := by
  have h : B (g i) = m.coord i := by
    apply m.ext
    intro j
    rw [hdual, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  exact DFunLike.congr_fun h x

/-- A diagonal expression for a dual-basis kernel determines the entries of the pairing. -/
theorem pairing_mul_eq_delta_of_diagonal_kernel
    (B : LinearMap.BilinForm K V) (g m : Module.Basis ι K V)
    (hdual : ∀ i j, B (g i) (m j) = if i = j then 1 else 0)
    (p : ι → V) (c : ι → K)
    (hkernel : (∑ i, g i ⊗ₜ[K] m i) = ∑ i, c i • (p i ⊗ₜ[K] p i)) (i j : ι) :
    c i * B (p i) (p j) = if i = j then 1 else 0 := by
  classical
  have hexp (x : V) : x = ∑ k, (c k * B (p k) x) • p k := by
    have h := congrArg (contractKernel B x) hkernel
    simp only [map_sum, contractKernel_tmul, map_smul, smul_smul,
      pairing_eq_coord_of_dual B g m hdual, m.sum_repr] at h
    exact h
  have hspan : ⊤ ≤ Submodule.span K (Set.range p) := by
    intro x _
    rw [hexp x]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self k))
  let b := basisOfTopLeSpanOfCardEqFinrank p hspan (Module.finrank_eq_card_basis m).symm
  have hb (k : ι) : b k = p k := by
    exact congrFun (coe_basisOfTopLeSpanOfCardEqFinrank p hspan _) k
  have h := hexp (p j)
  rw [← hb j] at h
  conv_rhs at h =>
    arg 2
    ext k
    rw [← hb k]
  have hc := congrArg (fun y : V ↦ b.repr y i) h
  simp only [Module.Basis.repr_self, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite,
    mul_one, mul_zero] at hc
  simpa only [hb, eq_comm] using hc.symm

/-- The ordinary orthogonality formula follows when the diagonal coefficients are nonzero. -/
theorem pairing_eq_of_diagonal_kernel
    (B : LinearMap.BilinForm K V) (g m : Module.Basis ι K V)
    (hdual : ∀ i j, B (g i) (m j) = if i = j then 1 else 0)
    (p : ι → V) (c : ι → K)
    (hkernel : (∑ i, g i ⊗ₜ[K] m i) = ∑ i, c i • (p i ⊗ₜ[K] p i)) (i j : ι) :
    B (p i) (p j) = if i = j then (c i)⁻¹ else 0 := by
  have h := pairing_mul_eq_delta_of_diagonal_kernel B g m hdual p c hkernel i j
  have hi := pairing_mul_eq_delta_of_diagonal_kernel B g m hdual p c hkernel i i
  rw [ite_eq_left rfl] at hi
  have hc : c i ≠ 0 := left_ne_zero_of_mul (hi.trans_ne one_ne_zero)
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact mul_left_cancel₀ hc (hi.trans (mul_inv_cancel₀ hc).symm)
  · rw [ite_eq_right hij] at h ⊢
    exact (mul_eq_zero.mp h).resolve_left hc

end QtSelection.Macdonald
