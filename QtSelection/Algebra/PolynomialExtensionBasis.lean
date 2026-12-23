import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Bases after adjoining polynomial variables
-/

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace QtSelection.Algebra

variable {σ V W : Type*} [CommRing V] [CommRing W] [Algebra V W]

/-- The coefficient extension algebra structure on the larger polynomial ring. -/
scoped instance polynomialExtensionAlgebra : Algebra (MvPolynomial σ V) (MvPolynomial σ W) :=
  (MvPolynomial.map (algebraMap V W)).toAlgebra

private def polynomialExtensionTensorEquiv :
    MvPolynomial σ V ⊗[V] W ≃ₐ[MvPolynomial σ V] MvPolynomial σ W := by
  let e := (Algebra.TensorProduct.comm V (MvPolynomial σ V) W).trans
    ((MvPolynomial.algebraTensorAlgEquiv V W).restrictScalars V)
  exact { e.toRingEquiv with
    commutes' := fun p ↦ show e (p ⊗ₜ[V] (1 : W)) = MvPolynomial.map (algebraMap V W) p by
      simp [e] }

variable {β : Type*}

/-- Adjoining the same indeterminates to the coefficient ring and to the
algebra takes a module basis to the corresponding basis of constants. -/
def polynomialExtensionBasis (b : Module.Basis β V W) :
    Module.Basis β (MvPolynomial σ V) (MvPolynomial σ W) :=
  (b.baseChange (MvPolynomial σ V)).map (polynomialExtensionTensorEquiv (σ := σ)).toLinearEquiv

@[simp]
theorem polynomialExtensionBasis_apply (b : Module.Basis β V W) (i : β) :
    polynomialExtensionBasis (σ := σ) b i = C (b i) := by
  rw [polynomialExtensionBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply]
  change (MvPolynomial.algebraTensorAlgEquiv V W) (b i ⊗ₜ[V] (1 : MvPolynomial σ V)) = _
  simp [Algebra.smul_def]

private def constantLinearMap : W →ₗ[V] MvPolynomial σ W where
  toFun := C
  map_add' := map_add C
  map_smul' a w := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    change C (algebraMap V W a * w) = C (algebraMap V W a) * C w
    exact map_mul C _ _

private theorem c_mem_span_constants (b : Module.Basis β V W) (s : Set β)
    {w : W} (hw : w ∈ Submodule.span V (b '' s)) :
    C w ∈ Submodule.span (MvPolynomial σ V) ((polynomialExtensionBasis (σ := σ) b) '' s) := by
  let L := Submodule.span (MvPolynomial σ V) ((polynomialExtensionBasis (σ := σ) b) '' s)
  have hTower : ∀ (a : V) (p : MvPolynomial σ W), (C a : MvPolynomial σ V) • p = a • p := by
    intro a p
    simp only [Algebra.smul_def]
    change map (algebraMap V W) (C a) * p = C (algebraMap V W a) * p
    rw [map_C]
  let L' : Submodule V (MvPolynomial σ W) :=
    { L.toAddSubmonoid with
      smul_mem' := fun a p hp ↦ hTower a p ▸ L.smul_mem (C a) hp }
  have hL : Submodule.span V (b '' s) ≤ L'.comap constantLinearMap :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.subset_span ⟨i, hi, polynomialExtensionBasis_apply b i⟩)
  exact hL hw

/-- A polynomial extension of an ideal spanned by selected basis elements is
spanned by the same constants over the polynomial coefficient algebra. -/
theorem map_C_restrictScalars_eq_span_polynomialExtensionBasis
    (b : Module.Basis β V W) (I : Ideal W) (s : Set β)
    (hI : I.restrictScalars V = Submodule.span V (b '' s)) :
    ((I.map (C : W →+* MvPolynomial σ W)).restrictScalars (MvPolynomial σ V)) =
      Submodule.span (MvPolynomial σ V) ((polynomialExtensionBasis (σ := σ) b) '' s) := by
  classical
  let L := Submodule.span (MvPolynomial σ V) ((polynomialExtensionBasis (σ := σ) b) '' s)
  apply le_antisymm
  · intro p hp
    have hc := MvPolynomial.mem_map_C_iff.mp (show p ∈ I.map C from hp)
    change p ∈ L
    rw [MvPolynomial.as_sum p]
    apply L.sum_mem
    intro d _
    have hd : p.coeff d ∈ Submodule.span V (b '' s) :=
      hI ▸ (show p.coeff d ∈ I.restrictScalars V from hc d)
    have hmon :
        (monomial d (1 : V) : MvPolynomial σ V) • C (p.coeff d) = monomial d (p.coeff d) := by
      change map (algebraMap V W) (monomial d 1) * C (p.coeff d) = _
      rw [map_monomial, map_one, mul_comm, C_mul_monomial, mul_one]
    rw [← hmon]
    exact L.smul_mem _ (c_mem_span_constants b s hd)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have hiI : b i ∈ I := by
      change b i ∈ I.restrictScalars V
      rw [hI]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    rw [polynomialExtensionBasis_apply]
    exact Ideal.mem_map_of_mem C hiI

end QtSelection.Algebra
