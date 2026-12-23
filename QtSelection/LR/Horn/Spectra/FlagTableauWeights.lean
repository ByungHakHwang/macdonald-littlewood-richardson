import QtSelection.LR.Horn.Spectra.FlagTableauProducts
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Diagonal weights of tableau products

Scaling the rows of the generic frame acts on a tableau product by the
monomial of its content. Its exponent at an alphabet letter counts all
occurrences of that letter in the tableau.
-/

noncomputable section

open scoped Matrix
open TauCeti

namespace QtSelection.LR.Horn

variable {R : Type*} [CommRing R] {n r : ℕ} {μ : YoungDiagram}

/-- Pull back a polynomial along left multiplication of its matrix
variables by a diagonal matrix. -/
def flagRowScaling (x : Fin n → R) :
    MvPolynomial (Fin n × Fin n) R →ₐ[R] MvPolynomial (Fin n × Fin n) R :=
  MvPolynomial.bind₁ fun ij ↦ MvPolynomial.C (x ij.1) * MvPolynomial.X ij

theorem flagRowScaling_flagPrefixMinor (x : Fin n → R) (h : r ≤ n) (v : Fin r → Fin n) :
    flagRowScaling x (flagPrefixMinor R h v) = (∏ i, x (v i)) • flagPrefixMinor R h v := by
  let M := (flagPrefixFrame h (Matrix.of fun i j ↦ (MvPolynomial.X (i,j) : MvPolynomial (Fin n × Fin n) R))).submatrix v id
  have hm : M.map (flagRowScaling x) = Matrix.diagonal (fun i ↦ MvPolynomial.C (x (v i))) * M := by
    ext i j
    simp [M, flagPrefixFrame, flagRowScaling]
  change flagRowScaling x M.det = _ • M.det
  rw [AlgHom.map_det]
  change (M.map (flagRowScaling x)).det = _
  rw [hm, Matrix.det_mul, Matrix.det_diagonal, ← map_prod, Algebra.smul_def]
  rfl

private theorem prod_flagTableauPrefixWeights (x : Fin n → R) (T : BoundedSSYT n μ) :
    (∏ j : Fin (μ.rowLen 0), ∏ i : Fin (μ.colLen j), x (tableauColumnIndex T j i)) =
      ∏ a : Fin n, x a ^ T.1.content a := by
  classical
  let y : ℕ → R := fun a ↦ if h : a < n then x ⟨a,h⟩ else 1
  have htranspose : (∏ c ∈ μ.transpose.cells, y (T.1 c.2 c.1)) = ∏ c ∈ μ.cells, y (T.1 c.1 c.2) := by
    apply Finset.prod_bij (fun c _ ↦ c.swap)
    · exact fun c hc ↦ YoungDiagram.mem_transpose.mp hc
    · intro c₁ _ c₂ _ he
      exact Prod.swap_injective he
    · intro c hc
      exact ⟨c.swap, YoungDiagram.mem_transpose.mpr (by simpa using hc), by simp⟩
    · intro c _
      rfl
  have hcolumns : (∏ j : Fin (μ.rowLen 0), ∏ i : Fin (μ.colLen j), x (tableauColumnIndex T j i)) =
      ∏ c ∈ μ.transpose.cells, y (T.1 c.2 c.1) := by
    rw [YoungDiagram.prod_cells_eq_prod_range μ.transpose (by rw [YoungDiagram.colLen_transpose])]
    simp_rw [YoungDiagram.rowLen_transpose]
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ ∏ i ∈ Finset.range (μ.colLen j), y (T.1 i j))]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ y (T.1 i j))]
    apply Finset.prod_congr rfl
    intro i _
    simp [y, tableauColumnIndex, T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)]
  rw [hcolumns, htranspose]
  have hmem (c : ℕ × ℕ) (hc : c ∈ μ.cells) : T.1 c.1 c.2 ∈ Finset.range n :=
    Finset.mem_range.mpr (T.entry_lt hc)
  rw [← Finset.prod_fiberwise_of_maps_to' hmem y]
  simp only [Finset.prod_const, ← SemistandardYoungTableau.content_apply]
  rw [← Fin.prod_univ_eq_prod_range (fun i ↦ y i ^ T.1.content i)]
  exact Finset.prod_congr rfl fun a _ ↦ by simp [y, a.isLt]

/-- A tableau product is an eigenvector for diagonal row scaling, with
the character monomial of its tableau content. -/
theorem flagRowScaling_tableauFlagProduct (x : Fin n → R) (h : μ.colLen 0 ≤ n) (T : BoundedSSYT n μ) :
    flagRowScaling x (tableauFlagProduct R h T) =
      (∏ a : Fin n, x a ^ T.1.content a) • tableauFlagProduct R h T := by
  rw [tableauFlagProduct, map_prod]
  simp_rw [flagRowScaling_flagPrefixMinor]
  rw [Finset.prod_smul, prod_flagTableauPrefixWeights]

end QtSelection.LR.Horn
