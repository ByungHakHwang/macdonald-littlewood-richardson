import QtSelection.LR.Horn.Spectra.FlagTableauStraightening
import QtSelection.LR.Horn.Spectra.FlagTableauWeights
import Mathlib.LinearAlgebra.Trace
import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# Schur character of the flag minor span

The tableau products form a basis of the span of all flag minor
products of the prescribed column lengths. Diagonal row scaling has
trace equal to the Schur polynomial evaluated at the diagonal entries.
-/

noncomputable section

open scoped Matrix
open Module TauCeti

namespace QtSelection.LR.Horn

variable {R : Type*} [CommRing R] {n : ℕ} {μ : YoungDiagram}

/-- The span of all flag minor products with the given shape's column lengths. -/
def flagMinorSpan (R : Type*) [CommRing R] (h : μ.colLen 0 ≤ n) : Submodule R (MvPolynomial (Fin n × Fin n) R) :=
  Submodule.span R (Set.range (columnFillingFlagProduct R h))

theorem flagMinorSpan_eq_span_tableauFlagProduct (R : Type*) [CommRing R] (h : μ.colLen 0 ≤ n) :
    flagMinorSpan R h = Submodule.span R (Set.range (tableauFlagProduct R h)) :=
  span_columnFillingFlagProduct_eq_span_tableauFlagProduct R h

/-- The basis of the flag minor span indexed by bounded semistandard tableaux. -/
def flagTableauBasis (R : Type*) [CommRing R] (h : μ.colLen 0 ≤ n) :
    Basis (BoundedSSYT n μ) R (flagMinorSpan R h) :=
  (Basis.span (linearIndependent_tableauFlagProduct R h)).map
    (LinearEquiv.ofEq _ _ (flagMinorSpan_eq_span_tableauFlagProduct R h).symm)

@[simp] theorem coe_flagTableauBasis (R : Type*) [CommRing R] (h : μ.colLen 0 ≤ n) (T : BoundedSSYT n μ) :
    ((flagTableauBasis R h T : flagMinorSpan R h) : MvPolynomial (Fin n × Fin n) R) =
      tableauFlagProduct R h T := by
  simp [flagTableauBasis]

private theorem flagRowScaling_flagMinorSpan (x : Fin n → R) (h : μ.colLen 0 ≤ n)
    (P : MvPolynomial (Fin n × Fin n) R) (hP : P ∈ flagMinorSpan R h) :
    flagRowScaling x P ∈ flagMinorSpan R h := by
  rw [flagMinorSpan_eq_span_tableauFlagProduct] at hP ⊢
  refine (Submodule.span_le (p := (Submodule.span R (Set.range (tableauFlagProduct R h))).comap
    (flagRowScaling x).toLinearMap)).mpr ?_ hP
  rintro _ ⟨T, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply,
    flagRowScaling_tableauFlagProduct]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self T))

/-- Diagonal row scaling as an endomorphism of the flag minor span. -/
def flagMinorSpanRowScaling (x : Fin n → R) (h : μ.colLen 0 ≤ n) :
    Module.End R (flagMinorSpan R h) :=
  (flagRowScaling x).toLinearMap.restrict (flagRowScaling_flagMinorSpan x h)

theorem flagMinorSpanRowScaling_apply_basis (x : Fin n → R) (h : μ.colLen 0 ≤ n) (T : BoundedSSYT n μ) :
    flagMinorSpanRowScaling x h (flagTableauBasis R h T) =
      (∏ a : Fin n, x a ^ T.1.content a) • flagTableauBasis R h T := by
  apply Subtype.ext
  change flagRowScaling x (flagTableauBasis R h T : MvPolynomial (Fin n × Fin n) R) =
    (∏ a : Fin n, x a ^ T.1.content a) • (flagTableauBasis R h T : MvPolynomial (Fin n × Fin n) R)
  rw [coe_flagTableauBasis, flagRowScaling_tableauFlagProduct]

/-- The trace of diagonal scaling on the actual minor span is the
value of the Schur polynomial at the diagonal entries. -/
theorem trace_flagMinorSpanRowScaling (x : Fin n → R) (h : μ.colLen 0 ≤ n) :
    LinearMap.trace R (flagMinorSpan R h) (flagMinorSpanRowScaling x h) =
      MvPolynomial.eval x (diagramSchurPoly n R μ) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R (flagTableauBasis R h), eval_diagramSchurPoly]
  apply Finset.sum_congr rfl
  intro T _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, flagMinorSpanRowScaling_apply_basis, map_smul,
    Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, BoundedSSYT.weight_apply]

end QtSelection.LR.Horn
