import QtSelection.Geometry.HamiltonianFlow.HilbertUnionGraph
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothTangentIsotropy

/-!
# Comparison with the original positive-length union graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The all-length ambient at positive lengths is the original graph ambient. -/
theorem hilbertTriple_eq_unionGraphAmbient :
    hilbertTriple S n m (n + m) = unionGraphAmbient S hn hm h := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ m => rfl

/-- The all-length graph closure agrees with the original one when both inputs
have positive length. -/
theorem hilbertUnionGraphClosure_eq_global :
    (hilbertUnionGraphMap S n m).image = globalUnionGraphClosure S hn hm h := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ m => rfl

/-- The identification of graph closures preserves the ambient inclusion. -/
@[reassoc]
theorem hilbertUnionGraphClosure_compare_ambient :
    eqToHom (hilbertUnionGraphClosure_eq_global S hn hm h) ≫
        (globalUnionGraphMap S hn hm h).imageι =
      (hilbertUnionGraphMap S n m).imageι ≫
        eqToHom (hilbertTriple_eq_unionGraphAmbient S hn hm h) := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ m =>
      change 𝟙 _ ≫ (globalUnionGraphMap S hn hm h).imageι =
        (globalUnionGraphMap S hn hm h).imageι ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]

private theorem hilbertTriple_compare_base :
    eqToHom (hilbertTriple_eq_unionGraphAmbient S hn hm h) ≫
        pullback.snd (inputPairToBase S hn hm) (ferrersToBase S h) ≫ ferrersToBase S h =
      hilbertTripleToBase S n m (n + m) := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ m =>
      change 𝟙 _ ≫ _ = _
      exact (Category.id_comp _).trans
        (pullback.condition (f := inputPairToBase S hn hm) (g := ferrersToBase S h)).symm

/-- The identification of graph closures preserves the structure map. -/
@[reassoc]
theorem hilbertUnionGraphClosure_compare_base :
    eqToHom (hilbertUnionGraphClosure_eq_global S hn hm h) ≫
        globalUnionGraphClosureToBase S hn hm h =
      hilbertUnionGraphClosureToBase S n m := by
  change eqToHom (hilbertUnionGraphClosure_eq_global S hn hm h) ≫
    (globalUnionGraphMap S hn hm h).imageι ≫
      pullback.snd (inputPairToBase S hn hm) (ferrersToBase S h) ≫ ferrersToBase S h = _
  rw [hilbertUnionGraphClosure_compare_ambient_assoc, hilbertTriple_compare_base]

end QtSelection.Geometry.MonomialChart.Atlas
