import QtSelection.LR.Horn.Spectra.CyclicPluckerFlag
import QtSelection.LR.Horn.Spectra.SingleFlagTensorPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The flag polynomial span as a cyclic dual

A linear functional on the cyclic flag space is determined by its
matrix coefficient on all full frames. The coefficient polynomials
span exactly the products of repeated prefix minors.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r N : ι → ℕ}

private abbrev Index (n : ℕ) (r N : ι → ℕ) := PluckerTensorIndex (Fin n) r N
private abbrev Polynomial (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ
private abbrev Span (h : ∀ s, r s ≤ n) (N : ι → ℕ) := (cyclicPluckerFlagSpan h N).toSubmodule

def cyclicFlagVector (h : ∀ s, r s ≤ n) (N : ι → ℕ) (G : Matrix (Fin n) (Fin n) ℂ) : Span h N :=
  ⟨cyclicPluckerFlagVector h N G, Submodule.subset_span ⟨G,rfl⟩⟩

/-- The matrix coefficient as a polynomial on one full frame. -/
def cyclicFlagCoefficientMap (h : ∀ s, r s ≤ n) (N : ι → ℕ) : Module.Dual ℂ (Span h N) →ₗ[ℂ] Polynomial n where
  toFun f := ∑ x : Index n r N, f ((Span h N).orthogonalProjectionOnto (EuclideanSpace.single x 1)) •
    singleFlagTensorPolynomial h N x
  map_add' f g := by simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp only [LinearMap.smul_apply, RingHom.id_apply, smul_smul, Finset.smul_sum, smul_eq_mul]

theorem eval_cyclicFlagCoefficientMap (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (f : Module.Dual ℂ (Span h N)) (G : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial.eval (fun (i,j) ↦ G i j) (cyclicFlagCoefficientMap h N f) =
      f (cyclicFlagVector h N G) := by
  classical
  let w := cyclicFlagVector h N G
  let U := Span h N
  let P := U.orthogonalProjectionOnto.toLinearMap
  have hSum : (∑ x : Index n r N, ((w.val x) • EuclideanSpace.single x (1 : ℂ))) = w.val := by
    let e := EuclideanSpace.basisFun (Index n r N) ℂ
    have hRep (x : Index n r N) : e.toBasis.repr w.val x = w.val x := rfl
    have hBasis (x : Index n r N) : e.toBasis x = EuclideanSpace.single x 1 := EuclideanSpace.basisFun_apply _ _ x
    simpa only [hRep,hBasis] using e.toBasis.sum_repr w.val
  have hWP : P w.val = w := U.orthogonalProjectionOnto_mem_subspace_eq_self w
  calc
    _ = ∑ x : Index n r N, w.val x * f (P (EuclideanSpace.single x 1)) := by
      simp only [cyclicFlagCoefficientMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        MvPolynomial.smul_eval, eval_singleFlagTensorPolynomial]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    _ = f (P (∑ x : Index n r N, w.val x • EuclideanSpace.single x (1 : ℂ))) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by rw [hSum, hWP]

private theorem cyclicFlagCoefficientMap_injective (h : ∀ s, r s ≤ n) (N : ι → ℕ) :
    Function.Injective (cyclicFlagCoefficientMap h N) := by
  rw [← LinearMap.ker_eq_bot]
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  ext w
  let U := Span h N
  let f₀ := f.comp U.orthogonalProjectionOnto.toLinearMap
  have hSpan : U ≤ f₀.ker := Submodule.span_le.mpr (by
    rintro _ ⟨G,rfl⟩
    have hEval := eval_cyclicFlagCoefficientMap h N f G
    rw [LinearMap.mem_ker.mp hf, map_zero] at hEval
    change f (U.orthogonalProjectionOnto (cyclicPluckerFlagVector h N G)) = 0
    exact (congrArg f (U.orthogonalProjectionOnto_mem_subspace_eq_self (cyclicFlagVector h N G))).trans hEval.symm)
  have hZero : f (U.orthogonalProjectionOnto w.val) = 0 := hSpan w.property
  rw [U.orthogonalProjectionOnto_mem_subspace_eq_self] at hZero
  exact hZero

private theorem range_cyclicFlagCoefficientMap (h : ∀ s, r s ≤ n) (N : ι → ℕ) :
    LinearMap.range (cyclicFlagCoefficientMap h N) = Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h N)) := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    let coord := (LinearMap.proj x).comp ((WithLp.linearEquiv 2 ℂ (Index n r N → ℂ)).toLinearMap.comp (Span h N).subtype)
    refine ⟨coord,?_⟩
    apply MvPolynomial.funext
    intro a
    let G := Matrix.of fun i j : Fin n ↦ a (i,j)
    have hG : (fun (i,j) ↦ G i j) = a := by
      funext z
      rcases z with ⟨i,j⟩
      rfl
    rw [← hG, eval_cyclicFlagCoefficientMap, eval_singleFlagTensorPolynomial]
    rfl

/-- The dual of the actual cyclic flag representation has the
prefix-minor polynomial span as its matrix coefficient model. -/
def cyclicFlagDualEquivCoordinateSpan (h : ∀ s, r s ≤ n) (N : ι → ℕ) :
    Module.Dual ℂ (Span h N) ≃ₗ[ℂ] Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h N)) :=
  (LinearEquiv.ofInjective _ (cyclicFlagCoefficientMap_injective h N)).trans
    (LinearEquiv.ofEq _ _ (range_cyclicFlagCoefficientMap h N))

theorem cyclicFlagDualEquivCoordinateSpan_val (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (f : Module.Dual ℂ (Span h N)) :
    (cyclicFlagDualEquivCoordinateSpan h N f).val = cyclicFlagCoefficientMap h N f := rfl

end QtSelection.LR.Horn
