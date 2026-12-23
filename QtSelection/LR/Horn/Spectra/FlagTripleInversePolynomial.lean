import QtSelection.LR.Horn.Spectra.DiagramFlagFrameAction
import QtSelection.LR.Horn.Spectra.FlagBoundaryHighestSlice
import QtSelection.LR.Horn.Spectra.FlagPairCoefficientFunctional
import QtSelection.LR.Horn.Spectra.InversePluckerTensorPolynomial

/-!
# Three-frame polynomials from inverse cyclic flag coefficients

For a linear map of two flag spaces to a third, the determinant-twisted
inverse of the third frame turns its head coefficient into a polynomial.
-/

noncomputable section

open scoped Matrix TensorProduct

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev r (i : Fin (n+1)) := i.val+1
private abbrev hr (i : Fin (n+1)) : r i ≤ n+1 := Nat.succ_le_of_lt i.isLt
private abbrev gaps (D : YoungDiagram) (i : Fin (n+1)) : ℕ := D.rowLen i - D.rowLen (i.val+1)

private theorem sum_gaps (D : YoungDiagram) (hD : D.colLen 0 ≤ n+1) :
    (∑ i : Fin (n+1), gaps D i) = D.rowLen 0 := by
  have h := Fintype.card_congr (rowGapPrefixSlotsEquiv hD)
  simpa [RowGapPrefixSlots, Fintype.card_sigma] using h

theorem reversalFlagFrame_mul_self (n : ℕ) : reversalFlagFrame n * reversalFlagFrame n = 1 := by
  have h : (Fin.revPerm : Equiv.Perm (Fin (n+1))) * Fin.revPerm = 1 := Equiv.ext Fin.rev_rev
  rw [← Matrix.permMatrix_mul, h, Matrix.permMatrix_one]

/-- The reversed frame changes the chart for the output flag. -/
theorem mul_reversalFlagFrame_apply (G : Frame n) (i j : Fin (n+1)) :
    (G * reversalFlagFrame n) i j = G i j.rev := by
  change ((fun k ↦ G i k) ᵥ* reversalFlagFrame n) j = G i j.rev
  rw [Matrix.vecMul_permMatrix]
  rfl

/-- Reversing both indices conjugates a matrix by the reversal frame. -/
theorem mul_reversalFlagFrame_eq_reverseConj (G : Frame n) :
    G * reversalFlagFrame n = reversalFlagFrame n * (G.submatrix Fin.rev Fin.rev) := by
  ext i j
  rw [mul_reversalFlagFrame_apply]
  change G i j.rev = (reversalFlagFrame n *ᵥ fun k ↦ G k.rev j.rev) i
  rw [Matrix.permMatrix_mulVec]
  simp

/-- The determinant-twisted head coefficient has a polynomial on all
frame triples with this inverse formula on invertible third frames. -/
theorem exists_flagTriplePolynomial_of_diagramFlagLinearMap
    (D E F : YoungDiagram) (hD : D.colLen 0 ≤ n+1) (hE : E.colLen 0 ≤ n+1) (hF : F.colLen 0 ≤ n+1)
    (L : diagramFlagSpace D hD ⊗[ℂ] diagramFlagSpace E hE →ₗ[ℂ] diagramFlagSpace F hF) :
    ∃ P : MvPolynomial (Fin 3 × Fin (n+1) × Fin (n+1)) ℂ, ∀ X : Fin 3 → Frame n, (X 2).det ≠ 0 →
      flagFrameEval X P = (X 2 * reversalFlagFrame n).det ^ F.rowLen 0 *
        diagramFlagHeadEval F hF
          (diagramFlagRepresentation F hF (X 2 * reversalFlagFrame n)⁻¹
            (L (diagramFlagFrameVector D hD (X 0) ⊗ₜ[ℂ] diagramFlagFrameVector E hE (X 1)))) := by
  classical
  let K := PluckerTensorIndex (Fin (n+1)) (r (n := n)) (gaps F)
  let head : K := pluckerHeadCoordinate hr (gaps F)
  let f (y : K) : Module.Dual ℂ (diagramFlagSpace D hD ⊗[ℂ] diagramFlagSpace E hE) :=
    (LinearMap.proj y).comp ((WithLp.linearEquiv 2 ℂ (K → ℂ)).toLinearMap.comp ((diagramFlagSpace F hF).subtype.comp L))
  have hCoeff (y : K) := exists_flagPairPolynomial_of_dualTensorFunction hr hr (f y)
  choose Q hQ using hCoeff
  let renamePair : (Fin 2 × Fin (n+1) × Fin (n+1)) → Fin 3 × Fin (n+1) × Fin (n+1) :=
    fun (s,i,j) ↦ (s.castSucc,i,j)
  let renameThird : (Fin (n+1) × Fin (n+1)) → Fin 3 × Fin (n+1) × Fin (n+1) :=
    fun (i,j) ↦ (2,i,j.rev)
  let P := ∑ y : K, (MvPolynomial.rename renameThird (inversePluckerTensorPolynomial r (gaps F) head y)) *
    (MvPolynomial.rename renamePair (Q y))
  refine ⟨P,fun X hZ ↦ ?_⟩
  let Z : Frame n := X 2 * reversalFlagFrame n
  have hDetZ : Z.det ≠ 0 := by
    change (X 2 * reversalFlagFrame n).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero hZ (reversalFrame_det_ne_zero n)
  let v := L (diagramFlagFrameVector D hD (X 0) ⊗ₜ[ℂ] diagramFlagFrameVector E hE (X 1))
  have hQ' (y : K) : flagFrameEval X (MvPolynomial.rename renamePair (Q y)) = v.val y := by
    change MvPolynomial.eval _ (MvPolynomial.rename _ (Q y)) = _
    rw [MvPolynomial.eval_rename]
    exact hQ y (X ∘ Fin.castSucc)
  have hI (y : K) : flagFrameEval X (MvPolynomial.rename renameThird
        (inversePluckerTensorPolynomial r (gaps F) head y)) =
          Z.det^F.rowLen 0 * pluckerTensorMatrix r (gaps F) Z⁻¹ head y := by
    change MvPolynomial.eval _ (MvPolynomial.rename _ _) = _
    rw [MvPolynomial.eval_rename]
    have hJ : (fun (i,j) ↦ Z i j) = (fun (s,i,j) ↦ X s i j) ∘ renameThird := by
      funext z
      rcases z with ⟨i,j⟩
      exact mul_reversalFlagFrame_apply (X 2) i j
    rw [← hJ, eval_inversePluckerTensorPolynomial _ _ _ hDetZ, sum_gaps F hF]
  change (MvPolynomial.eval (fun (s,i,j) ↦ X s i j)) P = _
  simp only [P, map_sum, map_mul]
  change (∑ y : K, flagFrameEval X (MvPolynomial.rename renameThird
      (inversePluckerTensorPolynomial r (gaps F) head y)) * flagFrameEval X (MvPolynomial.rename renamePair (Q y))) = _
  simp_rw [hI, hQ', mul_assoc, ← Finset.mul_sum]
  rfl

end QtSelection.LR.Horn
