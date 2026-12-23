import Mathlib.LinearAlgebra.Trace

/-!
# Trace of an action on a finite direct sum

An action preserving the summands has trace equal to the sum of its
traces on those summands. This uses the actual direct sum equivalence
and applies separately at each diagonal matrix in a character computation.
-/

noncomputable section

open scoped Matrix
open Module

namespace QtSelection.LR.Horn

variable {K ι V : Type*} [Field K]
variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

private theorem dfinsuppBasis_repr {η : ι → Type*} (b : ∀ i, Basis (η i) K (W i))
    (x : Π₀ i, W i) (z : Σ i, η i) :
    (DFinsupp.basis b).repr x z = (b z.1).repr (x z.1) z.2 := rfl

private theorem dfinsuppBasis_apply [DecidableEq ι] {η : ι → Type*} (b : ∀ i, Basis (η i) K (W i))
    (z : Σ i, η i) : (DFinsupp.basis b) z = DFinsupp.single z.1 (b z.1 z.2) := by
  classical
  apply Basis.apply_eq_iff.mpr
  ext z'
  rcases z with ⟨i,j⟩
  rcases z' with ⟨i',j'⟩
  rw [dfinsuppBasis_repr]
  by_cases hi : i = i'
  · subst i'
    simp [Finsupp.single_apply, Sigma.mk.injEq]
  · simp [DFinsupp.single_eq_of_ne (Ne.symm hi), hi]

variable [Fintype ι]

/-- An endomorphism acting separately on the finitely many summands
has trace equal to the sum of the individual traces. -/
theorem trace_dfinsupp_mapRange [∀ i, FiniteDimensional K (W i)] (F : ∀ i, W i →ₗ[K] W i) :
    LinearMap.trace K (Π₀ i, W i) (DFinsupp.mapRange.linearMap F) =
      ∑ i, LinearMap.trace K (W i) (F i) := by
  classical
  let b (i : ι) := Module.finBasis K (W i)
  rw [LinearMap.trace_eq_matrix_trace K (DFinsupp.basis b), Matrix.trace, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_eq_matrix_trace K (b i), Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, dfinsuppBasis_apply,
    DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single, dfinsuppBasis_repr,
    DFinsupp.single_eq_same]

variable [AddCommGroup V] [Module K V]

/-- Trace additivity transferred through an actual direct sum
equivalence on which the actions intertwine summand by summand. -/
theorem trace_eq_sum_of_dfinsupp_equiv [∀ i, FiniteDimensional K (W i)] [DecidableEq ι]
    (e : (Π₀ i, W i) ≃ₗ[K] V) (f : V →ₗ[K] V) (F : ∀ i, W i →ₗ[K] W i)
    (h : ∀ i x, f (e (DFinsupp.single i x)) = e (DFinsupp.single i (F i x))) :
    LinearMap.trace K V f = ∑ i, LinearMap.trace K (W i) (F i) := by
  let A := DFinsupp.mapRange.linearMap F
  have hcomm : f.comp e.toLinearMap = e.toLinearMap.comp A := by
    apply DFinsupp.lhom_ext
    intro i x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, A, DFinsupp.mapRange.linearMap_apply,
      DFinsupp.mapRange_single] using h i x
  have hconj : e.conj A = f := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change e (A (e.symm (e y))) = f (e y)
    rw [e.symm_apply_apply]
    exact (LinearMap.congr_fun hcomm y).symm
  rw [← hconj, LinearMap.trace_conj']
  exact trace_dfinsupp_mapRange F

end QtSelection.LR.Horn
