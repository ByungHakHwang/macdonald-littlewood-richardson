module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import PartitionDivision.Macdonald.SelfAdjoint
public import QtSelection.Macdonald.PowerSumPairing.Tensor

/-!
# From Cauchy polynomial identities to finite Macdonald pairings

The two alphabets represent symmetric tensors faithfully. Consequently a
diagonal power-sum expansion of the Cauchy polynomial determines the
corresponding entries of the finite Macdonald pairing.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace QtSelection.Macdonald

open MvPolynomial

variable {K : Type*} [Field K]

private abbrev SymHom (N d : ℕ) :=
  TauCeti.symmetricHomogeneousSubmodule (Fin N) K d

private def tensorToCauchyPolynomial (N d : ℕ) :
    SymHom (K := K) N d ⊗[K] SymHom (K := K) N d →ₗ[K]
      MvPolynomial (Fin N ⊕ Fin N) K :=
  (tensorEquivSum K (Fin N) (Fin N) K).toAlgHom.toLinearMap.comp
    (TensorProduct.map (SymHom (K := K) N d).subtype (SymHom (K := K) N d).subtype)

private theorem tensorToCauchyPolynomial_injective (N d : ℕ) :
    Function.Injective (tensorToCauchyPolynomial (K := K) N d) := by
  let _ : Module.Free K (MvPolynomial (Fin N) K) := Module.Free.of_divisionRing _ _
  let _ : Module.Free K (SymHom (K := K) N d) := Module.Free.of_divisionRing _ _
  let _ : Module.Flat K (MvPolynomial (Fin N) K) := Module.Flat.of_free
  let _ : Module.Flat K (SymHom (K := K) N d) := Module.Flat.of_free
  apply (tensorEquivSum K (Fin N) (Fin N) K).injective.comp
  exact TensorProduct.map_injective_of_flat_flat _ _
    (SymHom (K := K) N d).subtype_injective (SymHom (K := K) N d).subtype_injective

private theorem tensorEquivSum_tmul {L R : Type*} (x : MvPolynomial L K) (y : MvPolynomial R K) :
    tensorEquivSum K L R K (x ⊗ₜ[K] y) = rename Sum.inl x * rename Sum.inr y := by
  have hleft : (tensorEquivSum K L R K).toAlgHom.comp
      (Algebra.TensorProduct.includeLeft (R := K) (S := K)) = rename Sum.inl := by
    apply algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, AlgEquiv.toAlgHom_apply, rename_X] using
      tensorEquivSum_X_tmul_one (R := K) (S := K) (ι := R) i
  have hright : (tensorEquivSum K L R K).toAlgHom.comp
      (Algebra.TensorProduct.includeRight (R := K)) = rename Sum.inr := by
    apply algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply, AlgEquiv.toAlgHom_apply, rename_X] using
      tensorEquivSum_one_tmul_X (R := K) (S := K) (σ := L) i
  have hmul : (x ⊗ₜ[K] (1 : MvPolynomial R K)) * ((1 : MvPolynomial L K) ⊗ₜ[K] y) =
      x ⊗ₜ[K] y := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [← hmul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hleft x) (DFunLike.congr_fun hright y)

private theorem tensorToCauchyPolynomial_tmul (N d : ℕ) (x y : SymHom (K := K) N d) :
    tensorToCauchyPolynomial N d (x ⊗ₜ[K] y) =
      rename Sum.inl (x : MvPolynomial (Fin N) K) *
        rename Sum.inr (y : MvPolynomial (Fin N) K) := by
  rw [tensorToCauchyPolynomial, LinearMap.comp_apply, TensorProduct.map_tmul]
  exact tensorEquivSum_tmul _ _

private theorem psum_pos_homogeneous (N r : ℕ) :
    (psum (Fin N) K r).IsHomogeneous r := by
  unfold psum
  exact IsHomogeneous.sum _ _ _ fun i _ ↦ by
    simpa only [one_mul] using (isHomogeneous_X (R := K) i).pow r

private theorem psumPart_properties (N : ℕ) (s : Multiset ℕ) :
    ((s.map (psum (Fin N) K)).prod).IsSymmetric ∧
      ((s.map (psum (Fin N) K)).prod).IsHomogeneous s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨by simp [IsSymmetric], by simp [isHomogeneous_one]⟩
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact ⟨(psum_isSymmetric _ _ _).mul ih.1, (psum_pos_homogeneous N r).mul ih.2⟩

/-- A product of power sums regarded as a homogeneous symmetric polynomial. -/
def powerSumVector (N : ℕ) {d : ℕ} (rho : d.Partition) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) K d :=
  ⟨psumPart (Fin N) K rho, TauCeti.mem_symmetricHomogeneousSubmodule.mpr
    (by simpa only [rho.parts_sum, psumPart] using psumPart_properties (K := K) N rho.parts)⟩

/-- A diagonal expansion of the Cauchy polynomial gives the corresponding formula for its
finite power-sum pairings. -/
theorem macdonaldPairing_powerSumVector_eq_of_kernelExpansion
    (N d : ℕ) (q t : K)
    (hdet : IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) q t d)))
    (c : {rho : d.Partition // rho.parts.card ≤ Fintype.card (Fin N)} → K)
    (hexp : macdonaldKernelPoly (N := N) q t d =
      ∑ rho : {rho : d.Partition // rho.parts.card ≤ Fintype.card (Fin N)},
        c rho • (rename Sum.inl (psumPart (Fin N) K rho.1) *
          rename Sum.inr (psumPart (Fin N) K rho.1)))
    (rho tau : {rho : d.Partition // rho.parts.card ≤ Fintype.card (Fin N)}) :
    macdonaldPairing hdet (powerSumVector N rho.1) (powerSumVector N tau.1) =
      if rho = tau then (c rho)⁻¹ else 0 := by
  classical
  let g := macdonaldGBasisOfIsUnit hdet
  let m := TauCeti.msymmBasis (Fin N) K d
  have hdual : ∀ i j, macdonaldPairing hdet (g i) (m j) = if i = j then 1 else 0 := by
    intro i j
    simpa only [g, m, coe_macdonaldGBasisOfIsUnit] using
      macdonaldPairing_macdonaldGFamily_msymmBasis hdet i j
  apply pairing_eq_of_diagonal_kernel (macdonaldPairing hdet) g m hdual
    (fun i ↦ powerSumVector N i.1) c
  apply tensorToCauchyPolynomial_injective (K := K) N d
  simp only [map_sum, map_smul, tensorToCauchyPolynomial_tmul, g, m,
    coe_macdonaldGBasisOfIsUnit, coe_macdonaldGFamily, TauCeti.coe_msymmBasis]
  exact hexp

end QtSelection.Macdonald
