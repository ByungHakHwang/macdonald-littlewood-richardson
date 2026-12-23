import QtSelection.LR.Horn.Spectra.InvariantOrbitLinearForm

/-!
# Polynomial invariant from an algebraic orbit separator

Tensor powers linearize the finitely many monomials of a separating
polynomial. The invariant extension of a linear form then gives a genuine
polynomial invariant.
-/

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace

namespace QtSelection.LR.Horn

variable {K : Type*} [Fintype K]

private def tensorPowerMatrix (J : Type*) [Fintype J] (A : Matrix K K ℂ) :
    Matrix (J → K) (J → K) ℂ :=
  Matrix.of fun x y ↦ ∏ j, A (x j) (y j)

omit [Fintype K] in
private theorem tensorPowerMatrix_one [DecidableEq K] (J : Type*) [Fintype J] [DecidableEq J] :
    tensorPowerMatrix J (1 : Matrix K K ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensorPowerMatrix]
  · obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra! he
      exact h (funext he)
    rw [Matrix.one_apply_ne h, tensorPowerMatrix, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

private theorem tensorPowerMatrix_mul (J : Type*) [Fintype J] [DecidableEq J]
    (A B : Matrix K K ℂ) :
    tensorPowerMatrix J (A * B) = tensorPowerMatrix J A * tensorPowerMatrix J B := by
  ext x y
  simp only [tensorPowerMatrix, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum fun j k ↦ A (x j) k * B k (y j)

omit [Fintype K] in
private theorem tensorPowerMatrix_adjoint (J : Type*) [Fintype J] (A : Matrix K K ℂ) :
    tensorPowerMatrix J Aᴴ = (tensorPowerMatrix J A)ᴴ := by
  ext x y
  simp only [tensorPowerMatrix, Matrix.of_apply, Matrix.conjTranspose_apply]
  exact (map_prod (starRingEnd ℂ) _ _).symm

private theorem tensorPowerMatrix_mulVec (J : Type*) [Fintype J] [DecidableEq J]
    (A : Matrix K K ℂ) (v : K → ℂ) (x : J → K) :
    (tensorPowerMatrix J A *ᵥ (fun y ↦ ∏ j, v (y j))) x = ∏ j, (A *ᵥ v) (x j) := by
  simp only [tensorPowerMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j k ↦ A (x j) k * v k).symm

variable {I : Type*} [Fintype I] [DecidableEq I] (J : I → Type*)
  [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]

private abbrev tensorLiftIndex := Σ a, J a → K

private def tensorLiftMatrix [DecidableEq K] :
    Matrix K K ℂ →* Matrix (tensorLiftIndex (K := K) J) (tensorLiftIndex (K := K) J) ℂ where
  toFun A := Matrix.blockDiagonal' fun a ↦ tensorPowerMatrix (J a) A
  map_one' := by
    simp only [tensorPowerMatrix_one]
    exact Matrix.blockDiagonal'_one
  map_mul' A B := by
    simp only [tensorPowerMatrix_mul, Matrix.blockDiagonal'_mul]

private def tensorLiftVector (v : K → ℂ) (x : tensorLiftIndex (K := K) J) : ℂ :=
  ∏ j, v (x.2 j)

private theorem tensorLiftMatrix_adjoint [DecidableEq K] (A : Matrix K K ℂ) :
    tensorLiftMatrix J Aᴴ = (tensorLiftMatrix J A)ᴴ := by
  simp [tensorLiftMatrix, tensorPowerMatrix_adjoint]

private theorem tensorLiftMatrix_mulVec [DecidableEq K] (A : Matrix K K ℂ) (v : K → ℂ) :
    tensorLiftMatrix J A *ᵥ tensorLiftVector J v = tensorLiftVector J (A *ᵥ v) := by
  funext x
  obtain ⟨a, x⟩ := x
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single a]
  · simp only [tensorLiftMatrix, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.blockDiagonal'_apply_eq]
    exact tensorPowerMatrix_mulVec (J a) A v x
  · intro b hb
    apply Finset.sum_eq_zero
    intro y _
    simp [tensorLiftMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ hb.symm]

/-- In an adjoint-closed complex matrix representation, an algebraic separator
of the origin from an orbit gives a polynomial invariant of positive degree
with nonzero value at the point. -/
theorem exists_invariant_polynomial_of_orbit_separator [DecidableEq K] {G : Type*} [Monoid G]
    (ρ : G →* Matrix K K ℂ) (adj : G → G) (hAdj : ∀ g, ρ (adj g) = (ρ g)ᴴ)
    (v : K → ℂ) (p : MvPolynomial K ℂ) (hp0 : MvPolynomial.eval 0 p = 0)
    (hp : ∀ g, MvPolynomial.eval (ρ g *ᵥ v) p = 1) :
    ∃ q : MvPolynomial K ℂ, MvPolynomial.eval 0 q = 0 ∧ MvPolynomial.eval v q = 1 ∧
      ∀ g x, MvPolynomial.eval (ρ g *ᵥ x) q = MvPolynomial.eval x q := by
  classical
  let I := {a // a ∈ p.support}
  let J (a : I) := Σ k : K, Fin (a.val k)
  let L := tensorLiftIndex (K := K) J
  let T : G →* Module.End ℂ (EuclideanSpace ℂ L) :=
    (Matrix.toLpLinAlgEquiv 2).toAlgHom.toMonoidHom.comp ((tensorLiftMatrix J).comp ρ)
  let lift (x : K → ℂ) : EuclideanSpace ℂ L := WithLp.toLp 2 (tensorLiftVector J x)
  have hT (g : G) : T g = (tensorLiftMatrix J (ρ g)).toEuclideanLin := rfl
  have hAct (g : G) (x : K → ℂ) : T g (lift x) = lift (ρ g *ᵥ x) := by
    rw [hT]
    exact congrArg (WithLp.toLp 2) (tensorLiftMatrix_mulVec J (ρ g) x)
  have hTAdj (g : G) (x y : EuclideanSpace ℂ L) :
      ⟪x, T g y⟫_ℂ = ⟪T (adj g) x, y⟫_ℂ := by
    rw [hT, hT, hAdj, tensorLiftMatrix_adjoint, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact (LinearMap.adjoint_inner_left (tensorLiftMatrix J (ρ g)).toEuclideanLin y x).symm
  let coord (s : L) : EuclideanSpace ℂ L →ₗ[ℂ] ℂ :=
    (LinearMap.proj s).comp (WithLp.linearEquiv 2 ℂ (L → ℂ)).toLinearMap
  let f : EuclideanSpace ℂ L →ₗ[ℂ] ℂ :=
    ∑ a : I, p.coeff a.val • coord ⟨a, fun j ↦ j.1⟩
  have hEval (x : K → ℂ) : f (lift x) = MvPolynomial.eval x p := by
    conv_rhs => rw [p.as_sum]
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum,
      MvPolynomial.eval_monomial, ← Finset.sum_attach p.support]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (p.coeff a.val * ·) ?_
    change (∏ j : J a, x j.1) = a.val.prod (fun k d ↦ x k ^ d)
    rw [Fintype.prod_sigma, Finsupp.prod_fintype _ _ (fun k ↦ pow_zero (x k))]
    exact Finset.prod_congr rfl fun k _ ↦ Fin.prod_const (a.val k) (x k)
  obtain ⟨F, hF, hInv⟩ := exists_invariant_linearForm_of_orbit_eq_one T adj hTAdj (lift v) f
    (fun g ↦ (congrArg f (hAct g v)).trans ((hEval (ρ g *ᵥ v)).trans (hp g)))
  let b := EuclideanSpace.basisFun L ℂ
  let q : MvPolynomial K ℂ := ∑ s : L, MvPolynomial.C (F (b s)) *
    ∏ j : J s.1, MvPolynomial.X (s.2 j)
  have hQ (x : K → ℂ) : MvPolynomial.eval x q = F (lift x) := by
    conv_rhs => rw [← b.toBasis.sum_repr (lift x)]
    simp only [q, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change F (b s) * (∏ j : J s.1, x (s.2 j)) = F ((lift x s) • b s)
    rw [map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hLift0 : lift 0 = 0 := by
    apply PiLp.ext
    intro s
    have hExp : s.1.val ≠ 0 := by
      intro he
      have hMem := (MvPolynomial.mem_support_iff.mp s.1.property : p.coeff s.1.val ≠ 0)
      rw [he, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, hp0] at hMem
      exact hMem rfl
    obtain ⟨k, hk⟩ : ∃ k, s.1.val k ≠ 0 := by
      by_contra! hh
      exact hExp (Finsupp.ext hh)
    let j : J s.1 := ⟨k, ⟨0, Nat.pos_of_ne_zero hk⟩⟩
    change (∏ j : J s.1, (0 : K → ℂ) (s.2 j)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ j) rfl
  refine ⟨q, ?_, (hQ v).trans hF, ?_⟩
  · rw [hQ, hLift0, map_zero]
  · intro g x
    rw [hQ, hQ, ← hAct, hInv]

end QtSelection.LR.Horn
