import QtSelection.LR.Horn.Spectra.HomogeneousRepresentationCoefficients
import QtSelection.LR.Horn.Spectra.AdjointSemisimplicity
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.Trace

/-!
# Polynomial tensor products and their simple constituents

Products of homogeneous polynomial actions add the degrees, and each
subrepresentation keeps the same coefficient degree. Adjoint closure
also gives semisimplicity of their tensor product.
-/

noncomputable section

open scoped Matrix TensorProduct InnerProductSpace

namespace QtSelection.LR.Horn

variable {m V W : Type*} [Fintype m] [DecidableEq m]

section Polynomial

variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (Matrix m m ℂ) V} {σ : Representation ℂ (Matrix m m ℂ) W}
  {d e : ℕ}

/-- Restricting an action to any subrepresentation preserves the
homogeneous polynomial coefficient degree. -/
theorem HasHomogeneousMatrixCoefficients.subrepresentation (hρ : HasHomogeneousMatrixCoefficients ρ d)
    (U : Subrepresentation ρ) : HasHomogeneousMatrixCoefficients U.toRepresentation d := by
  intro f v
  obtain ⟨p,hHom,hEv⟩ := hρ (Subspace.dualLift U.toSubmodule f) v.val
  refine ⟨p,hHom,fun A ↦ ?_⟩
  rw [hEv A]
  exact Subspace.dualLift_of_subtype (U.toRepresentation A v)

/-- The coefficient polynomials of the tensor product have the sum of
the two homogeneous degrees. -/
theorem HasHomogeneousMatrixCoefficients.tprod [FiniteDimensional ℂ V]
    (hρ : HasHomogeneousMatrixCoefficients ρ d) (hσ : HasHomogeneousMatrixCoefficients σ e) :
    HasHomogeneousMatrixCoefficients (ρ.tprod σ) (d+e) := by
  classical
  intro f v
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    let b := Module.finBasis ℂ V
    let f' (i : Fin (Module.finrank ℂ V)) := f.comp (TensorProduct.mk ℂ V W (b i))
    let P (i : Fin (Module.finrank ℂ V)) := representationCoefficientPolynomial hρ (b.coord i) x
    let Q (i : Fin (Module.finrank ℂ V)) := representationCoefficientPolynomial hσ (f' i) y
    refine ⟨∑ i, P i * Q i, ?_, fun A ↦ ?_⟩
    · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
        (representationCoefficientPolynomial_isHomogeneous hρ (b.coord i) x).mul
          (representationCoefficientPolynomial_isHomogeneous hσ (f' i) y)
    · simp only [map_sum, map_mul, P, Q, matrixPolynomialEval_representationCoefficientPolynomial,
        Representation.tprod_apply, TensorProduct.map_tmul]
      calc
        _ = ∑ i : Fin (Module.finrank ℂ V), f ((b.repr (ρ A x) i • b i) ⊗ₜ[ℂ] σ A y) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
          rfl
        _ = f ((ρ A x) ⊗ₜ[ℂ] σ A y) := by rw [← map_sum, ← TensorProduct.sum_tmul, b.sum_repr]
  | add x y ihx ihy =>
    obtain ⟨p,hp,hx⟩ := ihx
    obtain ⟨q,hq,hy⟩ := ihy
    refine ⟨p+q,hp.add hq,fun A ↦ ?_⟩
    calc
      matrixPolynomialEval A (p+q) = matrixPolynomialEval A p + matrixPolynomialEval A q :=
        map_add (MvPolynomial.eval (fun z : m × m ↦ A z.1 z.2)) p q
      _ = f ((ρ.tprod σ) A x) + f ((ρ.tprod σ) A y) := congrArg₂ (· + ·) (hx A) (hy A)
      _ = f ((ρ.tprod σ) A (x+y)) := by rw [map_add, map_add]

end Polynomial

end QtSelection.LR.Horn
