import QtSelection.LR.Horn.Spectra.FlagPluckerSemiInvariant

/-!
# Polynomial coordinates of one flag tensor

All repeated minors are taken from the same full frame. Their product
evaluates to the corresponding Plücker coordinate of that frame.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] {n : ℕ} {r : ι → ℕ}

/-- A tensor coordinate as a polynomial in the entries of one full
frame, used for every chosen prefix. -/
def singleFlagTensorPolynomial (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (x : PluckerTensorIndex (Fin n) r N) : MvPolynomial (Fin n × Fin n) ℂ :=
  ∏ p : Σ s, Fin (N s),
    ((flagPrefixFrame (h p.1) (Matrix.of fun i j ↦ MvPolynomial.X (i,j))).submatrix
      (Set.powersetCard.ofFinEmbEquiv.symm (x p)) id).det

theorem eval_singleFlagTensorPolynomial (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (G : Matrix (Fin n) (Fin n) ℂ) (x : PluckerTensorIndex (Fin n) r N) :
    MvPolynomial.eval (fun (i,j) ↦ G i j) (singleFlagTensorPolynomial h N x) =
      flagPrefixTensor h N (fun _ ↦ G) x := by
  classical
  simp only [singleFlagTensorPolynomial, flagPrefixTensor, pluckerTensorCoordinate, map_prod, RingHom.map_det]
  apply Finset.prod_congr rfl
  intro p _
  congr 1
  ext i j
  simp [flagPrefixFrame]

end QtSelection.LR.Horn
