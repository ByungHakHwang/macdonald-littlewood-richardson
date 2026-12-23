import QtSelection.LR.Horn.Spectra.CyclicFlagCoefficientSpan
import QtSelection.LR.Horn.Spectra.SingleFlagWeightShape

/-!
# Schur character of the cyclic flag representation

The coefficient equivalence identifies the linear transpose of a
diagonal matrix action with diagonal row scaling on the minor span.
The tableau basis therefore computes the trace of the actual action.
-/

noncomputable section

open scoped Matrix
open TauCeti

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r : ι → ℕ}
variable {μ : YoungDiagram}

private abbrev Span (h : ∀ s, r s ≤ n) (N : ι → ℕ) := (cyclicPluckerFlagSpan h N).toSubmodule
private abbrev Polynomial (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

private theorem eval_flagRowScaling (x : Fin n → ℂ) (G : Matrix (Fin n) (Fin n) ℂ) (P : Polynomial n) :
    MvPolynomial.eval (fun (i,j) ↦ G i j) (flagRowScaling x P) =
      MvPolynomial.eval (fun (i,j) ↦ (Matrix.diagonal x * G) i j) P := by
  simp only [← MvPolynomial.aeval_eq_eval, flagRowScaling, MvPolynomial.aeval_bind₁]
  apply congrArg (fun a : Fin n × Fin n → ℂ ↦ MvPolynomial.aeval a P)
  funext z
  rcases z with ⟨i,j⟩
  simp

private theorem cyclicFlagVector_diagonal (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (x : Fin n → ℂ) (G : Matrix (Fin n) (Fin n) ℂ) :
    (cyclicPluckerFlagSpan h N).toRepresentation (Matrix.diagonal x) (cyclicFlagVector h N G) =
      cyclicFlagVector h N (Matrix.diagonal x * G) := by
  apply Subtype.ext
  exact pluckerTensorRepresentation_cyclicPluckerFlagVector h N _ _

private theorem flagRowScaling_cyclicFlagCoefficientMap (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (x : Fin n → ℂ) (f : Module.Dual ℂ (Span h N)) :
    cyclicFlagCoefficientMap h N (Module.Dual.transpose ((cyclicPluckerFlagSpan h N).toRepresentation
      (Matrix.diagonal x)) f) = flagRowScaling x (cyclicFlagCoefficientMap h N f) := by
  apply MvPolynomial.funext
  intro a
  let G := Matrix.of fun i j : Fin n ↦ a (i,j)
  have hG : (fun (i,j) ↦ G i j) = a := by
    funext z
    rcases z with ⟨i,j⟩
    rfl
  rw [← hG, eval_flagRowScaling, eval_cyclicFlagCoefficientMap, eval_cyclicFlagCoefficientMap]
  change f ((cyclicPluckerFlagSpan h N).toRepresentation (Matrix.diagonal x) (cyclicFlagVector h N G)) = _
  rw [cyclicFlagVector_diagonal]

/-- The cyclic flag space and its tableau model have the same dimension. -/
theorem finrank_cyclicPluckerFlagSpan_eq_flagMinorSpan (h : ∀ s, r s ≤ n) (N : ι → ℕ) (hμ : μ.colLen 0 ≤ n)
    (hSpan : Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h N)) = flagMinorSpan ℂ hμ) :
    Module.finrank ℂ (Span h N) = Module.finrank ℂ (flagMinorSpan ℂ hμ) := by
  rw [← Subspace.dual_finrank_eq, (cyclicFlagDualEquivCoordinateSpan h N).finrank_eq, hSpan]

/-- The Schur character attached to the genuine cyclic flag action. -/
theorem trace_cyclicPluckerFlagSpan_diagonal (h : ∀ s, r s ≤ n) (N : ι → ℕ) (hμ : μ.colLen 0 ≤ n)
    (hSpan : Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h N)) = flagMinorSpan ℂ hμ)
    (x : Fin n → ℂ) :
    LinearMap.trace ℂ (Span h N) ((cyclicPluckerFlagSpan h N).toRepresentation (Matrix.diagonal x)) =
      MvPolynomial.eval x (diagramSchurPoly n ℂ μ) := by
  let e : Module.Dual ℂ (Span h N) ≃ₗ[ℂ] flagMinorSpan ℂ hμ :=
    (cyclicFlagDualEquivCoordinateSpan h N).trans (LinearEquiv.ofEq _ _ hSpan)
  let F := (cyclicPluckerFlagSpan h N).toRepresentation (Matrix.diagonal x)
  have he : e.conj (Module.Dual.transpose F) = flagMinorSpanRowScaling x hμ := by
    apply LinearMap.ext
    intro P
    obtain ⟨f,rfl⟩ := e.surjective P
    change e (Module.Dual.transpose F (e.symm (e f))) = flagMinorSpanRowScaling x hμ (e f)
    rw [e.symm_apply_apply]
    apply Subtype.ext
    change (cyclicFlagDualEquivCoordinateSpan h N (Module.Dual.transpose F f)).val =
      flagRowScaling x (cyclicFlagDualEquivCoordinateSpan h N f).val
    rw [cyclicFlagDualEquivCoordinateSpan_val, cyclicFlagDualEquivCoordinateSpan_val]
    exact flagRowScaling_cyclicFlagCoefficientMap h N x f
  change LinearMap.trace ℂ (Span h N) F = _
  rw [← LinearMap.trace_transpose' F, ← LinearMap.trace_conj' _ e, he, trace_flagMinorSpanRowScaling]

end QtSelection.LR.Horn
