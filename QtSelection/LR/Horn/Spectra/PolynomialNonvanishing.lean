import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

/-!
# Dense nonvanishing sets in complex coordinate charts

A nonzero polynomial stays nonzero as a polynomial along a line joining
an arbitrary point to some point of nonvanishing. Every neighborhood of
the original point then contains a point outside the zero set.
-/

noncomputable section

open scoped Topology

namespace QtSelection.LR.Horn

/-- A nonzero multivariate polynomial has dense nonvanishing locus in the
ordinary topology on complex coordinate space. -/
theorem dense_eval_ne_zero {ι : Type*} {P : MvPolynomial ι ℂ} (hP : P ≠ 0) :
    Dense {x : ι → ℂ | MvPolynomial.eval x P ≠ 0} := by
  obtain ⟨y, hy⟩ : ∃ y : ι → ℂ, MvPolynomial.eval y P ≠ 0 := by
    by_contra! h
    apply hP
    exact MvPolynomial.funext fun v ↦ by simp only [h v, map_zero]
  intro x
  rw [mem_closure_iff_nhds]
  intro V hV
  let line (t : ℂ) (i : ι) := x i + t * (y i - x i)
  let Q := MvPolynomial.eval₂ Polynomial.C
    (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) P
  have hEval (t : ℂ) : Q.eval t = MvPolynomial.eval (line t) P := by
    change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C _ P) = _
    rw [MvPolynomial.eval₂_comp_left]
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
      ext c
      exact Polynomial.eval_C
    rw [hC, MvPolynomial.eval₂_id]
    apply congrArg (fun z : ι → ℂ ↦ MvPolynomial.eval z P)
    funext i
    simp [line]
  have hOne : line 1 = y := by
    funext i
    simp [line]
  have hQ : Q ≠ 0 := by
    intro h
    apply hy
    rw [← hOne, ← hEval, h, Polynomial.eval_zero]
  have hDense : Dense {t : ℂ | Q.eval t ≠ 0} := by
    have h := (dense_univ : Dense (Set.univ : Set ℂ)).sdiff_finite
      (Polynomial.finite_setOfPred_isRoot hQ)
    simpa [Set.sdiff_eq, Set.compl_ofPred, Polynomial.IsRoot.def] using h
  have hLine : Continuous line := continuous_pi fun i ↦
    continuous_const.add (continuous_id.mul continuous_const)
  have hZero : line 0 = x := by
    funext i
    simp [line]
  have hNear : line ⁻¹' V ∈ 𝓝 0 := hLine.continuousAt (hZero ▸ hV)
  obtain ⟨t, ht, hNear'⟩ := hDense.inter_nhds_nonempty hNear
  exact ⟨line t, hNear', fun hz ↦ ht ((hEval t).trans hz)⟩

end QtSelection.LR.Horn
