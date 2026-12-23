import QtSelection.LR.Horn.Spectra.CyclicPluckerFlag

/-!
# Homogeneous polynomial matrix coefficients of the tensor action

The generic compound tensor matrix has homogeneous entries of degree
equal to the total sizes of its repeated row subsets.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {m ι : Type*} [LinearOrder m] [Fintype ι]

private abbrev Generic (m : Type*) := Matrix m m (MvPolynomial (m × m) ℂ)

private def genericSquareMatrix (m : Type*) : Generic m := Matrix.of fun i j ↦ MvPolynomial.X (i,j)

/-- The compound tensor action over the polynomial ring in the
entries of the acting matrix. -/
def pluckerTensorMatrixPolynomial (r N : ι → ℕ) :
    Matrix (PluckerTensorIndex m r N) (PluckerTensorIndex m r N) (MvPolynomial (m × m) ℂ) :=
  Matrix.of fun x y ↦ ∏ p : Σ s, Fin (N s),
    ((genericSquareMatrix m).submatrix (Set.powersetCard.ofFinEmbEquiv.symm (x p))
      (Set.powersetCard.ofFinEmbEquiv.symm (y p))).det

theorem eval_pluckerTensorMatrixPolynomial (r N : ι → ℕ) (G : Matrix m m ℂ) (x y : PluckerTensorIndex m r N) :
    MvPolynomial.eval (fun (i,j) ↦ G i j) (pluckerTensorMatrixPolynomial r N x y) = pluckerTensorMatrix r N G x y := by
  simp only [pluckerTensorMatrixPolynomial, pluckerTensorMatrix, pluckerCompoundMatrix, Matrix.of_apply,
    map_prod, RingHom.map_det]
  apply Finset.prod_congr rfl
  intro p _
  apply congrArg Matrix.det
  ext i j
  simp [genericSquareMatrix]

omit [LinearOrder m] [Fintype ι] in
private theorem isHomogeneous_det_genericSubmatrix {k : ℕ} (s t : Fin k → m) :
    ((genericSquareMatrix m).submatrix s t).det.IsHomogeneous k := by
  rw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  have hProd : (∏ i : Fin k, (genericSquareMatrix m).submatrix s t (σ i) i).IsHomogeneous k := by
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin k ↦ (genericSquareMatrix m).submatrix s t (σ i) i) (fun _ ↦ 1)
      (fun i _ ↦ MvPolynomial.isHomogeneous_X ℂ (s (σ i), t i))
    have hDegree : (∑ _i : Fin k, (1 : ℕ)) = k := by simp
    exact Eq.mp (congrArg (fun d ↦ (∏ i : Fin k, (genericSquareMatrix m).submatrix s t (σ i) i).IsHomogeneous d)
      hDegree) h
  simpa only [map_intCast] using hProd.C_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- Each generic action coefficient has the total degree of the
repeated minors. -/
theorem isHomogeneous_pluckerTensorMatrixPolynomial (r N : ι → ℕ) (x y : PluckerTensorIndex m r N) :
    (pluckerTensorMatrixPolynomial r N x y).IsHomogeneous (∑ s, N s * r s) := by
  unfold pluckerTensorMatrixPolynomial
  simp only [Matrix.of_apply]
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun p : Σ s, Fin (N s) ↦ ((genericSquareMatrix m).submatrix (Set.powersetCard.ofFinEmbEquiv.symm (x p))
      (Set.powersetCard.ofFinEmbEquiv.symm (y p))).det) (fun p ↦ r p.1)
    (fun p _ ↦ isHomogeneous_det_genericSubmatrix _ _)
  have hDegree : (∑ p : Σ s, Fin (N s), r p.1) = ∑ s, N s * r s := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro s _
    simp
  exact hDegree ▸ h

end QtSelection.LR.Horn
