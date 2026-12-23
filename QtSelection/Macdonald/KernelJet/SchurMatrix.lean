import QtSelection.Macdonald.KernelJet.PolynomialSeries
import QtSelection.Macdonald.KernelJet.SchurCauchy

/-!
# Schur coordinates of the Macdonald kernel and Gram matrix

In any coefficient ring in which the generating basis is invertible, the
coefficient matrix of the kernel is inverse to the pairing matrix. This is
the finite tensor expression of g-m duality.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Macdonald.KernelJet

open Finset MvPolynomial TauCeti Module TensorProduct

abbrev SchurIndex (N d : ℕ) :=
  {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin N)}

variable {R : Type*} [CommRing R] {N d : ℕ}

private abbrev H (N : ℕ) (R : Type*) [CommRing R] (d : ℕ) :=
  TauCeti.symmetricHomogeneousSubmodule (Fin N) R d

/-- Regard a matrix of Schur coefficients as a tensor of two homogeneous polynomials. -/
def tensorOfMatrix (M : Matrix (SchurIndex N d) (SchurIndex N d) R) :
    H N R d ⊗[R] H N R d :=
  ∑ ij : SchurIndex N d × SchurIndex N d,
    M ij.1 ij.2 • ((schurPolyBasis (Fin N) R d ij.1) ⊗ₜ[R]
      (schurPolyBasis (Fin N) R d ij.2))

theorem tensorOfMatrix_injective :
    Function.Injective (tensorOfMatrix (R := R) (N := N) (d := d)) := by
  classical
  intro M M' h
  ext i j
  let b := (schurPolyBasis (Fin N) R d).tensorProduct (schurPolyBasis (Fin N) R d)
  have hre (M : Matrix (SchurIndex N d) (SchurIndex N d) R) :
      b.repr (tensorOfMatrix M) (i, j) = M i j := by
    unfold tensorOfMatrix
    have hvec (p : SchurIndex N d × SchurIndex N d) :
        b p = (schurPolyBasis (Fin N) R d p.1) ⊗ₜ[R] (schurPolyBasis (Fin N) R d p.2) :=
      Module.Basis.tensorProduct_apply' _ _ _
    simp_rw [← hvec]
    exact congrFun (b.repr_sum_self (fun p ↦ M p.1 p.2)) (i, j)
  exact (hre M).symm.trans ((congrArg (fun v ↦ b.repr v (i, j)) h).trans (hre M'))

/-- The polynomial of a matrix of coefficients in the exterior product of two Schur bases. -/
def polynomialOfMatrix (M : Matrix (SchurIndex N d) (SchurIndex N d) R) :
    MvPolynomial (Fin N ⊕ Fin N) R :=
  ∑ i : SchurIndex N d, ∑ j : SchurIndex N d,
    M i j • (rename Sum.inl (schurPoly (Fin N) R i.1) *
      rename Sum.inr (schurPoly (Fin N) R j.1))

private theorem polynomialOfMatrix_eq_embedding
    (M : Matrix (SchurIndex N d) (SchurIndex N d) R) :
    polynomialOfMatrix M = (sumAlgEquiv R (Fin N) (Fin N)).symm
      (macdonaldKernelEmbedding (Fin N) R d (tensorOfMatrix M)) := by
  simp only [polynomialOfMatrix, tensorOfMatrix, Fintype.sum_prod_type, map_sum, map_smul,
    macdonaldKernelEmbedding_tmul, coe_schurPolyBasis, map_mul, sumAlgEquiv_symm_map_C,
    sumAlgEquiv_symm_C_eq_rename]

theorem polynomialOfMatrix_injective :
    Function.Injective (polynomialOfMatrix (R := R) (N := N) (d := d)) := by
  intro a b h
  rw [polynomialOfMatrix_eq_embedding, polynomialOfMatrix_eq_embedding] at h
  exact tensorOfMatrix_injective (macdonaldKernelEmbedding_injective
    ((sumAlgEquiv R (Fin N) (Fin N)).symm.injective h))

/-- The coefficients of the kernel in the outer product of two Schur bases. -/
def kernelCoordinates (q t : R) (N d : ℕ) :
    Matrix (SchurIndex N d) (SchurIndex N d) R :=
  fun i j ↦
    ((schurPolyBasis (Fin N) R d).tensorProduct (schurPolyBasis (Fin N) R d)).repr
      (∑ ν : SchurIndex N d, macdonaldGFamily (Fin N) q t d ν ⊗ₜ[R]
        msymmBasis (Fin N) R d ν) (i, j)

private theorem tensorOfMatrix_kernelCoordinates (q t : R) :
    tensorOfMatrix (kernelCoordinates q t N d) =
      ∑ ν : SchurIndex N d, macdonaldGFamily (Fin N) q t d ν ⊗ₜ[R]
        msymmBasis (Fin N) R d ν := by
  let b := (schurPolyBasis (Fin N) R d).tensorProduct (schurPolyBasis (Fin N) R d)
  let k : H N R d ⊗[R] H N R d :=
    ∑ ν : SchurIndex N d, macdonaldGFamily (Fin N) q t d ν ⊗ₜ[R] msymmBasis (Fin N) R d ν
  change tensorOfMatrix (fun i j ↦ b.repr k (i, j)) = k
  unfold tensorOfMatrix
  simpa only [b, Module.Basis.tensorProduct_apply'] using b.sum_repr k

/-- Expanding the Schur coordinates gives the actual kernel polynomial. -/
theorem polynomialOfMatrix_kernelCoordinates (q t : R) :
    polynomialOfMatrix (kernelCoordinates q t N d) = kernelPoly (N := N) q t d := by
  rw [polynomialOfMatrix_eq_embedding, tensorOfMatrix_kernelCoordinates,
    macdonaldKernelEmbedding_sum, sumAlgEquiv_symm_macdonaldKernel]

/-- The Schur Gram matrix. -/
def schurGram (B : LinearMap.BilinForm R (H N R d)) :
    Matrix (SchurIndex N d) (SchurIndex N d) R :=
  fun i j ↦ B (schurPolyBasis (Fin N) R d i) (schurPolyBasis (Fin N) R d j)

/-- The pairing with dual generating and monomial bases has inverse matrix given by the kernel. -/
theorem schurGram_mul_kernelCoordinates {q t : R}
    (hd : IsUnit ((msymmBasis (Fin N) R d).det (macdonaldGFamily (Fin N) q t d))) :
    schurGram (macdonaldPairing hd) * kernelCoordinates q t N d = 1 := by
  classical
  let b := schurPolyBasis (Fin N) R d
  let m := msymmBasis (Fin N) R d
  let g := macdonaldGBasisOfIsUnit hd
  let B := macdonaldPairing hd
  have hrepr (i j : SchurIndex N d) :
      kernelCoordinates q t N d i j =
        ∑ a : SchurIndex N d, b.repr (g a) i * b.repr (m a) j := by
    simp only [kernelCoordinates, map_sum, Finsupp.finsetSum_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, b, g, m, coe_macdonaldGBasisOfIsUnit, smul_eq_mul,
      mul_comm]
  ext i j
  rw [Matrix.mul_apply]
  simp only [schurGram, hrepr]
  change (∑ k : SchurIndex N d, B (b i) (b k) *
    ∑ a : SchurIndex N d, b.repr (g a) k * b.repr (m a) j) = _
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul]
  have hrew (a : SchurIndex N d) :
      ∑ k : SchurIndex N d, B (b i) (b k) * b.repr (g a) k = m.repr (b i) a := by
    calc
      _ = B (b i) (g a) := by
        conv_rhs => rw [← b.sum_repr (g a)]
        rw [map_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = B (g a) (b i) := (isSymm_macdonaldPairing hd).eq _ _
      _ = m.repr (b i) a := by
        rw [macdonaldPairing_apply]
        change (∑ μ : SchurIndex N d, g.repr (g a) μ * m.repr (b i) μ) = _
        simp only [Module.Basis.repr_self, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
          sum_ite_eq, mem_univ, ite_true]
  simp_rw [hrew]
  have hsum := congrArg (fun x ↦ b.repr x j) (m.sum_repr (b i))
  simp only [map_sum, map_smul, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    smul_eq_mul, Module.Basis.repr_self] at hsum
  simpa only [Matrix.one_apply, Finsupp.single_apply] using hsum

end QtSelection.Macdonald.KernelJet
