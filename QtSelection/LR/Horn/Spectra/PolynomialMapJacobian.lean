import QtSelection.LR.Horn.Spectra.PolynomialMapDifferential

/-!
# Generic Jacobian invertibility of square polynomial maps

Minimal relations for the input coordinates have nonzero specialized
derivatives in characteristic zero. Differentiating these relations
forces the square polynomial Jacobian to have nonzero determinant.
Another minimal relation excludes all critical points from the fibres
over a principal open in the target.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]

private theorem exists_minimal_aevalTower_relation (P : τ → MvPolynomial σ k)
    (hCard : Fintype.card σ ≤ Fintype.card τ) (H : MvPolynomial σ k) :
    ∃ f : Polynomial (MvPolynomial τ k), f ≠ 0 ∧ Polynomial.aevalTower (MvPolynomial.aeval P) H f = 0 ∧
      ∀ g : Polynomial (MvPolynomial τ k), g ≠ 0 → Polynomial.aevalTower (MvPolynomial.aeval P) H g = 0 →
        f.natDegree ≤ g.natDegree := by
  classical
  have hPlus : Fintype.card σ < Fintype.card (Option τ) := by rw [Fintype.card_option]; omega
  obtain ⟨g, hg, hRel⟩ := exists_polynomial_relation_of_card_lt (fun i ↦ Option.elim i H P) hPlus
  let D (d : ℕ) := ∃ f : Polynomial (MvPolynomial τ k), f ≠ 0 ∧
    Polynomial.aevalTower (MvPolynomial.aeval P) H f = 0 ∧ f.natDegree = d
  let F := MvPolynomial.optionEquivLeft k τ g
  have hF : F ≠ 0 := fun h ↦ hg ((MvPolynomial.optionEquivLeft k τ).injective
    (h.trans (MvPolynomial.optionEquivLeft k τ).map_zero.symm))
  have hFE : Polynomial.aevalTower (MvPolynomial.aeval P) H F = 0 :=
    (aeval_option_eq_aevalTower P H g).symm.trans hRel
  let hEx : ∃ d, D d := ⟨F.natDegree, F, hF, hFE, rfl⟩
  obtain ⟨f, hf, hEval, hMin⟩ := Nat.find_spec hEx
  refine ⟨f, hf, hEval, fun p hp hpEval ↦ ?_⟩
  rw [hMin]
  exact Nat.find_min' hEx ⟨p, hp, hpEval, rfl⟩

private theorem exists_coordinate_relation_deriv_ne_zero [CharZero k]
    (P : τ → MvPolynomial σ k) (hCard : Fintype.card σ ≤ Fintype.card τ)
    (hIndependent : AlgebraicIndependent k P) (i : σ) :
    ∃ g : MvPolynomial (Option τ) k,
      MvPolynomial.aeval (fun j ↦ Option.elim j (MvPolynomial.X i) P) g = 0 ∧
      MvPolynomial.aeval (fun j ↦ Option.elim j (MvPolynomial.X i) P) (MvPolynomial.pderiv none g) ≠ 0 := by
  let H : MvPolynomial σ k := MvPolynomial.X i
  obtain ⟨f, hf, hEval, hMin⟩ := exists_minimal_aevalTower_relation P hCard H
  have hDegree : f.natDegree ≠ 0 := by
    intro h
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h
    have hZero : MvPolynomial.aeval P (f.coeff 0) = 0 := by
      rwa [hC, Polynomial.aevalTower_C] at hEval
    exact hf (hC.trans (by rw [hIndependent.eq_zero_of_aeval_eq_zero _ hZero, map_zero]))
  have hDerivative : Polynomial.aevalTower (MvPolynomial.aeval P) H f.derivative ≠ 0 := by
    intro h
    have hLe := hMin f.derivative (Polynomial.derivative_ne_zero.mpr hDegree) h
    exact (Polynomial.natDegree_derivative_lt hDegree).not_ge hLe
  let g := (MvPolynomial.optionEquivLeft k τ).symm f
  have he : MvPolynomial.optionEquivLeft k τ g = f := (MvPolynomial.optionEquivLeft k τ).apply_symm_apply f
  refine ⟨g, ?_, ?_⟩
  · change MvPolynomial.aeval (fun j ↦ Option.elim j H P) g = 0
    rw [aeval_option_eq_aevalTower, he]
    exact hEval
  · change MvPolynomial.aeval (fun j ↦ Option.elim j H P) (MvPolynomial.pderiv none g) ≠ 0
    rw [aeval_option_eq_aevalTower, optionEquivLeft_pderiv_none, he]
    exact hDerivative

/-- The square formal Jacobian, with rows indexed by outputs and columns
by partial differentiation variables. -/
def polynomialJacobian (P : σ → MvPolynomial σ k) : Matrix σ σ (MvPolynomial σ k) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv j (P i)

/-- Algebraic independence of a square polynomial tuple makes its
Jacobian determinant nonzero in characteristic zero. -/
theorem polynomialJacobian_det_ne_zero_of_algebraicIndependent [CharZero k] [DecidableEq σ]
    (P : σ → MvPolynomial σ k) (hIndependent : AlgebraicIndependent k P) :
    (polynomialJacobian P).det ≠ 0 := by
  classical
  have hRel (i : σ) := exists_coordinate_relation_deriv_ne_zero P le_rfl hIndependent i
  choose g hZero hD using hRel
  let F (i : σ) (j : Option σ) := Option.elim j (MvPolynomial.X i) P
  let G : Matrix σ σ (MvPolynomial σ k) := Matrix.of fun i j ↦
    MvPolynomial.aeval (F i) (MvPolynomial.pderiv (some j) (g i))
  let d (i : σ) := MvPolynomial.aeval (F i) (MvPolynomial.pderiv none (g i))
  have hMat : G * polynomialJacobian P = Matrix.diagonal (fun i ↦ -d i) := by
    apply Matrix.ext
    intro i j
    have h := pderiv_aeval_eq_sum (F i) j (g i)
    rw [hZero i, map_zero, Fintype.sum_option] at h
    change 0 = d i * MvPolynomial.pderiv j (MvPolynomial.X i) + ∑ l,
      MvPolynomial.aeval (F i) (MvPolynomial.pderiv (some l) (g i)) * MvPolynomial.pderiv j (P l) at h
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    change (∑ l, MvPolynomial.aeval (F i) (MvPolynomial.pderiv (some l) (g i)) *
      MvPolynomial.pderiv j (P l)) = if i = j then -d i else 0
    by_cases he : i = j
    · subst j
      rw [MvPolynomial.pderiv_X_self, mul_one] at h
      rw [ite_eq_left rfl]
      exact eq_neg_of_add_eq_zero_right h.symm
    · rw [MvPolynomial.pderiv_X_of_ne he, mul_zero, zero_add] at h
      rw [ite_eq_right he]
      exact h.symm
  have hDet := congrArg Matrix.det hMat
  rw [Matrix.det_mul, Matrix.det_diagonal] at hDet
  have hProd : (∏ i, -d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ neg_ne_zero.mpr (hD i))
  exact (mul_ne_zero_iff.mp (hDet.symm ▸ hProd)).2

private theorem exists_aeval_multiple_of_nonzero (P : τ → MvPolynomial σ k)
    (hCard : Fintype.card σ ≤ Fintype.card τ) {H : MvPolynomial σ k} (hH : H ≠ 0) :
    ∃ f : MvPolynomial τ k, f ≠ 0 ∧ H ∣ MvPolynomial.aeval P f := by
  obtain ⟨g, hg, hEval, hMin⟩ := exists_minimal_aevalTower_relation P hCard H
  let E := Polynomial.aevalTower (MvPolynomial.aeval P : MvPolynomial τ k →ₐ[k] MvPolynomial σ k) H
  have hC : g.coeff 0 ≠ 0 := by
    intro h
    have hDiv : (Polynomial.X : Polynomial (MvPolynomial τ k)) ∣ g := Polynomial.X_dvd_iff.mpr h
    obtain ⟨u, hU⟩ := hDiv
    have hu : u ≠ 0 := fun hZero ↦ hg (by rw [hU, hZero, mul_zero])
    have hEvalU := hEval
    rw [hU, map_mul, Polynomial.aevalTower_X, mul_eq_zero] at hEvalU
    have hLe := hMin u hu (hEvalU.resolve_left hH)
    rw [hU, Polynomial.natDegree_mul Polynomial.X_ne_zero hu, Polynomial.natDegree_X] at hLe
    omega
  have hG := congrArg (fun w : Polynomial (MvPolynomial τ k) ↦ E w) (Polynomial.X_mul_divX_add g)
  change E _ = E g at hG
  change E g = 0 at hEval
  rw [map_add, map_mul, hEval] at hG
  rw [show E Polynomial.X = H from Polynomial.aevalTower_X _ _,
    show E (Polynomial.C (g.coeff 0)) = MvPolynomial.aeval P (g.coeff 0) from Polynomial.aevalTower_C _ _ _] at hG
  refine ⟨g.coeff 0, hC, -E g.divX, ?_⟩
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_right hG

/-- Over a principal open in its target, a square polynomial map in
characteristic zero has nonzero Jacobian at every preimage. -/
theorem exists_principal_open_nonzero_polynomialJacobian [CharZero k] [DecidableEq σ]
    (P : σ → MvPolynomial σ k) :
    ∃ f : MvPolynomial σ k, f ≠ 0 ∧ ∀ (x y : σ → k), MvPolynomial.eval y f ≠ 0 →
      (fun i ↦ MvPolynomial.eval x (P i)) = y →
      MvPolynomial.eval x (polynomialJacobian P).det ≠ 0 := by
  by_cases hIndependent : AlgebraicIndependent k P
  · obtain ⟨f, hf, u, hU⟩ := exists_aeval_multiple_of_nonzero P le_rfl
      (polynomialJacobian_det_ne_zero_of_algebraicIndependent P hIndependent)
    refine ⟨f, hf, fun x y hy hxy ↦ ?_⟩
    have h := congrArg (MvPolynomial.aeval x : MvPolynomial σ k →ₐ[k] k) hU
    rw [MvPolynomial.comp_aeval_apply, map_mul] at h
    change MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (P i)) f =
      MvPolynomial.eval x (polynomialJacobian P).det * MvPolynomial.eval x u at h
    rw [hxy] at h
    exact (mul_ne_zero_iff.mp (h ▸ hy)).1
  · have hRel : ∃ f : MvPolynomial σ k, f ≠ 0 ∧ MvPolynomial.aeval P f = 0 := by
      by_contra! h
      exact hIndependent (algebraicIndependent_iff.mpr (fun f hf ↦ by by_contra hNe; exact (h f hNe) hf))
    obtain ⟨f, hf, hF⟩ := hRel
    refine ⟨f, hf, fun x y hy hxy ↦ ?_⟩
    have h := congrArg (MvPolynomial.aeval x : MvPolynomial σ k →ₐ[k] k) hF
    rw [map_zero, MvPolynomial.comp_aeval_apply] at h
    change MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (P i)) f = 0 at h
    exact (hy (hxy ▸ h)).elim

end QtSelection.LR.Horn
