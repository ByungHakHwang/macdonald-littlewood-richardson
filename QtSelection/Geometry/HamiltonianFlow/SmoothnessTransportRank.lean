import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Recovering a nonvanishing minor from matrix rank

Choose independent columns spanning the column space, then choose
independent rows of the resulting matrix.
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

private theorem exists_independent_subfamily {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (v : ι → V) :
    ∃ a : Fin (Module.finrank K (Submodule.span K (Set.range v))) ↪ ι,
      LinearIndependent K (v ∘ a) := by
  obtain ⟨w, hw, _, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose a ha using hw
  have hv : v ∘ a = w := funext ha
  have hinj : Function.Injective a := by
    intro i j hij
    apply hi.injective
    rw [← hv]
    exact congrArg v hij
  exact ⟨⟨a, hinj⟩, hv.symm ▸ hi⟩

/-- A matrix of rank (r) over a field has a nonvanishing square minor of size (r). -/
theorem exists_rank_minor {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (M : Matrix m n K) :
    ∃ (a : Fin M.rank ↪ m) (b : Fin M.rank ↪ n), (M.submatrix a b).det ≠ 0 := by
  classical
  have hCols : ∃ b : Fin M.rank ↪ n, LinearIndependent K (M.col ∘ b) := by
    rw [M.rank_eq_finrank_span_cols]
    exact exists_independent_subfamily M.col
  obtain ⟨b, hb⟩ := hCols
  let N := M.submatrix id b
  have hN : LinearIndependent K N.col := hb
  have hRank : N.rank = M.rank := by
    simpa only [N.rank_eq_finrank_span_cols, Set.finrank, Fintype.card_fin] using
      (linearIndependent_iff_card_eq_finrank_span.mp hN).symm
  obtain ⟨c, hc⟩ := exists_independent_subfamily (K := K) N.row
  let e := (finCongr (N.rank_eq_finrank_span_row.symm.trans hRank).symm).toEmbedding
  let a := e.trans c
  have ha : LinearIndependent K (N.row ∘ a) := hc.comp e e.injective
  refine ⟨a, b, Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_row ?_)⟩
  exact ha

end QtSelection.Geometry.HamiltonianFlow
