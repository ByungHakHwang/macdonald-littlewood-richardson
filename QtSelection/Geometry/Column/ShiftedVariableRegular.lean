import QtSelection.Geometry.Column.VariableRegular
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Regularity and evaluation of shifted polynomial variables
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MvPolynomial RingTheory.Sequence

variable {B ι : Type*} [CommRing B] (b : ι → B)

/-- Translation takes each variable to the variable minus the prescribed
coefficient. -/
def mvPolynomialTranslate : MvPolynomial ι B ≃ₐ[B] MvPolynomial ι B :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i - C (b i)) (aeval fun i ↦ X i + C (b i))
    (by ext i; simp) (by ext i; simp)

@[simp]
theorem mvPolynomialTranslate_X (i : ι) :
    mvPolynomialTranslate b (X i) = X i - C (b i) :=
  aeval_X _ _

/-- Translation preserves weak regularity of the full sequence of variables. -/
theorem shiftedVariables_isWeaklyRegular {n : ℕ} (v : Fin n → B) :
    IsWeaklyRegular (MvPolynomial (Fin n) B) (List.ofFn fun i ↦ X i - C (v i)) := by
  let e := (mvPolynomialTranslate v).toRingEquiv
  have h := e.toAddEquiv.isWeaklyRegular_congr
    (as := List.ofFn (X (R := B) (σ := Fin n)))
    (bs := (List.ofFn (X (R := B) (σ := Fin n))).map e)
    (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun r _ x ↦ e.map_mul r x))
  have hm : (List.ofFn (X (R := B) (σ := Fin n))).map e = List.ofFn (fun i ↦ X i - C (v i)) := by
    exact (List.ofFn_comp' (X (R := B) (σ := Fin n)) e).symm.trans
      (congrArg List.ofFn (funext (mvPolynomialTranslate_X v)))
  exact hm ▸ h.mp (mvPolynomial_X_isWeaklyRegular B n)

/-- Evaluation at the prescribed coefficients identifies the quotient by the
shifted variables with the original coefficient ring. -/
def shiftedVariableQuotientEquiv :
    (MvPolynomial ι B ⧸ Ideal.span (Set.range fun i ↦ X i - C (b i))) ≃ₐ[B] B := by
  let J : Ideal (MvPolynomial ι B) := Ideal.span (Set.range fun i ↦ X i - C (b i))
  let q := Ideal.Quotient.mkₐ B J
  let e : MvPolynomial ι B →ₐ[B] B := aeval b
  have hJ : J ≤ RingHom.ker e.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change e (X i - C (b i)) = 0
    simp [e]
  let f : (MvPolynomial ι B ⧸ J) →ₐ[B] B := Ideal.Quotient.liftₐ J e hJ
  let g : B →ₐ[B] (MvPolynomial ι B ⧸ J) := Algebra.ofId B _
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · ext
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change g (e (X i)) = q (X i)
    rw [show e (X i) = b i from aeval_X _ _]
    have hz : q (X i - C (b i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm

@[simp]
theorem shiftedVariableQuotientEquiv_mk (p : MvPolynomial ι B) :
    shiftedVariableQuotientEquiv b (Ideal.Quotient.mk _ p) = aeval b p := rfl

end QtSelection.Geometry.Column
