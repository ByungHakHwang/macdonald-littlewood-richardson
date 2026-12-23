import QtSelection.LR.Horn.Spectra.InverseMinorNumerator
import QtSelection.LR.Horn.Spectra.PluckerTensorHomogeneousMatrix

/-!
# Polynomial coefficients of determinant-twisted inverse flag actions

Each inverse maximal minor uses one determinant in its denominator.
The tensor of all prefix minors therefore admits a polynomial inverse
formula after twisting by as many determinants as there are columns.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {m ι : Type*} [Fintype m] [LinearOrder m] [Fintype ι]

private abbrev genericFrame (m : Type*) : Matrix m m (MvPolynomial (m × m) ℂ) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i,j)

/-- Each coefficient of the determinant-twisted inverse tensor action
is a polynomial in the original frame. -/
def inversePluckerTensorPolynomial (r N : ι → ℕ) :
    Matrix (PluckerTensorIndex m r N) (PluckerTensorIndex m r N) (MvPolynomial (m × m) ℂ) :=
  Matrix.of fun x y ↦ ∏ p : Σ s, Fin (N s),
    (replaceMinorColumns (Set.powersetCard.ofFinEmbEquiv.symm (x p)).toEmbedding
      (Set.powersetCard.ofFinEmbEquiv.symm (y p)) (genericFrame m)).det

theorem eval_inversePluckerTensorPolynomial (r N : ι → ℕ) (G : Matrix m m ℂ) (hG : G.det ≠ 0)
    (x y : PluckerTensorIndex m r N) :
    MvPolynomial.eval (fun (i,j) ↦ G i j) (inversePluckerTensorPolynomial r N x y) =
      G.det^(∑ s, N s) * pluckerTensorMatrix r N G⁻¹ x y := by
  classical
  have hFrame : (MvPolynomial.eval (fun z : m × m ↦ G z.1 z.2)).mapMatrix (genericFrame m) = G := by
    ext i j
    simp
  simp only [inversePluckerTensorPolynomial, pluckerTensorMatrix, pluckerCompoundMatrix, Matrix.of_apply,
    map_prod, RingHom.map_det, mapMatrix_replaceMinorColumns]
  rw [hFrame]
  simp_rw [← det_mul_inverseMinor_eq_det_replaceMinorColumns _ _ G hG]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin]

end QtSelection.LR.Horn
