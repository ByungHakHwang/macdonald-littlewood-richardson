import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Contraction by a covector on exterior powers

Contraction is the zero-quadratic-form instance of Clifford contraction. It
lowers exterior degree and commutes with maps that preserve the covectors.
-/

noncomputable section

namespace QtSelection.Geometry.Character

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Left contraction by a covector. -/
def exteriorContraction (a : M →ₗ[R] R) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.contractLeft (Q := 0) a

@[simp]
theorem exteriorContraction_algebraMap (a : M →ₗ[R] R) (r : R) :
    exteriorContraction a (algebraMap R (ExteriorAlgebra R M) r) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap _ a r

@[simp]
theorem exteriorContraction_one (a : M →ₗ[R] R) : exteriorContraction a 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ a

@[simp]
theorem exteriorContraction_ι (a : M →ₗ[R] R) (v : M) :
    exteriorContraction a (ExteriorAlgebra.ι R v) = algebraMap R _ (a v) :=
  CliffordAlgebra.contractLeft_ι _ a v

/-- Contraction across a first exterior factor. -/
theorem exteriorContraction_ι_mul (a : M →ₗ[R] R) (v : M) (w : ExteriorAlgebra R M) :
    exteriorContraction a (ExteriorAlgebra.ι R v * w) =
      a v • w - ExteriorAlgebra.ι R v * exteriorContraction a w :=
  CliffordAlgebra.contractLeft_ι_mul a v w

/-- Exterior maps intertwine contraction after pulling the covector back. -/
theorem exteriorContraction_natural (f : M →ₗ[R] N) (a' : N →ₗ[R] R) (w : ExteriorAlgebra R M) :
    exteriorContraction a' (ExteriorAlgebra.map f w) =
      ExteriorAlgebra.map f (exteriorContraction (a'.comp f) w) := by
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [(ExteriorAlgebra.map f).commutes, exteriorContraction_algebraMap,
      exteriorContraction_algebraMap, map_zero]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | ι_mul w v hw =>
    change exteriorContraction a' (ExteriorAlgebra.map f (ExteriorAlgebra.ι R v * w)) = _
    simp only [map_mul, ExteriorAlgebra.map_apply_ι, exteriorContraction_ι_mul, map_sub, map_smul,
      LinearMap.comp_apply, hw]

/-- Contraction of a wedge has one signed term for each factor removed. -/
theorem exteriorContraction_ιMulti (a : M →ₗ[R] R) {n : ℕ} (v : Fin (n + 1) → M) :
    exteriorContraction a (ExteriorAlgebra.ιMulti R (n + 1) v) =
      ∑ i : Fin (n + 1), ((-1 : R) ^ i.val * a (v i)) •
        ExteriorAlgebra.ιMulti R n (v ∘ i.succAbove) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_succ]
    simp [Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ExteriorAlgebra.ιMulti_succ_apply, exteriorContraction_ι_mul,
      ih (Matrix.vecTail v)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, sub_eq_add_neg]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ExteriorAlgebra.ιMulti_succ_apply (v ∘ i.succ.succAbove)]
    have htail : Matrix.vecTail (v ∘ i.succ.succAbove) = (Matrix.vecTail v) ∘ i.succAbove := by
      funext j
      simp [Matrix.vecTail, Function.comp_apply]
    rw [htail]
    simp only [Matrix.vecTail, Function.comp_apply, Fin.succ_succAbove_zero, Fin.val_succ,
      pow_succ, mul_neg_one, neg_mul, mul_smul_comm, neg_smul]

/-- Contraction sends exterior degree `n+1` into exterior degree `n`. -/
theorem exteriorContraction_mem_exteriorPower (a : M →ₗ[R] R) {n : ℕ} {w : ExteriorAlgebra R M}
    (hw : w ∈ ⋀[R]^(n + 1) M) : exteriorContraction a w ∈ ⋀[R]^n M := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R] at hw
  have h : Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R (n + 1))) ≤
      (⋀[R]^n M).comap (exteriorContraction a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change exteriorContraction a (ExteriorAlgebra.ιMulti R (n + 1) v) ∈ ⋀[R]^n M
    rw [exteriorContraction_ιMulti]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (ExteriorAlgebra.ιMulti_range R n ⟨v ∘ i.succAbove, rfl⟩)
  exact h hw

/-- Contraction restricted to consecutive exterior powers. -/
def exteriorPowerContraction (a : M →ₗ[R] R) (n : ℕ) : ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M :=
  ((exteriorContraction a).domRestrict _).codRestrict _ (fun w ↦ exteriorContraction_mem_exteriorPower a w.property)

@[simp]
theorem exteriorPowerContraction_apply (a : M →ₗ[R] R) (n : ℕ) (w : ⋀[R]^(n + 1) M) :
    (exteriorPowerContraction a n w : ExteriorAlgebra R M) = exteriorContraction a w :=
  rfl

end QtSelection.Geometry.Character
