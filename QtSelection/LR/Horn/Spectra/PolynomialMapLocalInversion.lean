import QtSelection.LR.Horn.Spectra.PolynomialMapJacobian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local invertibility of square polynomial maps at generic fibres

The formal partial derivatives give the strict Fréchet derivative of
a polynomial map. For square maps in characteristic zero, the generic
Jacobian theorem gives a local inverse at every point over a principal open.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {k σ τ : Type*} [NontriviallyNormedField k] [Fintype σ] [Fintype τ]

private def polynomialDifferential (p : MvPolynomial σ k) (x : σ → k) : (σ → k) →L[k] k :=
  ∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i p) • ContinuousLinearMap.proj i

private theorem polynomialDifferential_apply (p : MvPolynomial σ k) (x z : σ → k) :
    polynomialDifferential p x z = ∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i p) * z i := by
  simp [polynomialDifferential]

private theorem hasStrictFDerivAt_eval (p : MvPolynomial σ k) (x : σ → k) :
    HasStrictFDerivAt (fun z ↦ MvPolynomial.eval z p) (polynomialDifferential p x) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : polynomialDifferential (MvPolynomial.C a) x = 0 := by
      ext z
      simp [polynomialDifferential_apply]
    simpa only [MvPolynomial.eval_C, h] using hasStrictFDerivAt_const a x
  | add p q hp hq =>
    have h : polynomialDifferential (p + q) x = polynomialDifferential p x + polynomialDifferential q x := by
      ext z
      simp [polynomialDifferential_apply, add_mul, Finset.sum_add_distrib]
    rw [h]
    simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p j hp =>
    have hX : HasStrictFDerivAt (𝕜 := k) (fun z : σ → k ↦ z j) (ContinuousLinearMap.proj j) x :=
      hasStrictFDerivAt_apply j x
    have h : polynomialDifferential (p * MvPolynomial.X j) x =
        MvPolynomial.eval x p • ContinuousLinearMap.proj j + x j • polynomialDifferential p x := by
      ext z
      have hSum : ∑ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial σ k)) * z i = z j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [MvPolynomial.pderiv_X_of_ne hij.symm]
        · simp
      simp only [polynomialDifferential_apply, MvPolynomial.pderiv_mul, map_add, map_mul,
        MvPolynomial.eval_X, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      rw [add_comm (MvPolynomial.eval x p * z j), ← hSum, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl (fun i _ ↦ by ring)
    rw [h]
    simpa only [map_mul, Pi.mul_def, MvPolynomial.eval_X] using hp.mul hX

private theorem hasStrictFDerivAt_polynomialJacobian [DecidableEq σ] [CompleteSpace k]
    (P : σ → MvPolynomial σ k) (x : σ → k)
    (h : MvPolynomial.eval x (polynomialJacobian P).det ≠ 0) :
    ∃ D : (σ → k) ≃L[k] (σ → k),
      HasStrictFDerivAt (fun z i ↦ MvPolynomial.eval z (P i)) (D : (σ → k) →L[k] (σ → k)) x := by
  let M := (MvPolynomial.eval x).mapMatrix (polynomialJacobian P)
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (by simpa only [M, RingHom.map_det] using h)
  let D := (M.toLinearEquiv (Pi.basisFun k σ) hM).toContinuousLinearEquiv
  refine ⟨D, ?_⟩
  apply hasStrictFDerivAt_pi''
  intro i
  have hRow : (ContinuousLinearMap.proj i).comp (D : (σ → k) →L[k] (σ → k)) =
      polynomialDifferential (P i) x := by
    ext z
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe]
    dsimp only [D]
    rw [LinearEquiv.coe_toContinuousLinearEquiv', Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply,
      polynomialDifferential_apply, Matrix.mulVec, dotProduct]
    rfl
  rw [hRow]
  exact hasStrictFDerivAt_eval (P i) x

/-- At every point over a principal open in the target, a polynomial
map in characteristic zero with equally many source and target coordinates
has an invertible strict derivative. -/
theorem exists_principal_open_invertible_strictFDeriv_polynomial [CharZero k] [CompleteSpace k]
    (P : τ → MvPolynomial σ k) (hCard : Fintype.card σ = Fintype.card τ) :
    ∃ f : MvPolynomial τ k, f ≠ 0 ∧ ∀ (x : σ → k) (y : τ → k), MvPolynomial.eval y f ≠ 0 →
      (fun i ↦ MvPolynomial.eval x (P i)) = y → ∃ D : (σ → k) ≃L[k] (τ → k),
        HasStrictFDerivAt (fun z i ↦ MvPolynomial.eval z (P i)) (D : (σ → k) →L[k] (τ → k)) x := by
  classical
  let e := Fintype.equivOfCardEq hCard
  let Q := P ∘ e
  obtain ⟨f, hf, hOpen⟩ := exists_principal_open_nonzero_polynomialJacobian Q
  refine ⟨MvPolynomial.rename e f, (MvPolynomial.rename_eq_zero_iff_of_injective f e.injective).not.mpr hf,
    fun x y hy hxy ↦ ?_⟩
  rw [MvPolynomial.eval_rename] at hy
  have hxyQ : (fun i ↦ MvPolynomial.eval x (Q i)) = y ∘ e := congrArg (· ∘ e) hxy
  obtain ⟨D, hD⟩ := hasStrictFDerivAt_polynomialJacobian Q x (hOpen x (y ∘ e) hy hxyQ)
  let E := ContinuousLinearEquiv.piCongrLeft (R := k) (fun _ : τ ↦ k) e
  refine ⟨D.trans E, ?_⟩
  have h := E.toContinuousLinearMap.hasStrictFDerivAt.comp x hD
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z ↦ by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    change Equiv.piCongrLeft (fun _ : τ ↦ k) e (fun i ↦ MvPolynomial.eval z (Q i)) (e j) = _
    rw [Equiv.piCongrLeft_apply_apply]
    rfl))

/-- On a principal open in the target of an equidimensional polynomial map,
the map is locally a homeomorphism at every preimage. -/
theorem exists_principal_open_locally_invertible_polynomial [CharZero k] [CompleteSpace k]
    (P : τ → MvPolynomial σ k) (hCard : Fintype.card σ = Fintype.card τ) :
    ∃ f : MvPolynomial τ k, f ≠ 0 ∧ ∀ (x : σ → k) (y : τ → k), MvPolynomial.eval y f ≠ 0 →
      (fun i ↦ MvPolynomial.eval x (P i)) = y → ∃ U : OpenPartialHomeomorph (σ → k) (τ → k),
        x ∈ U.source ∧ y ∈ U.target ∧ (U : (σ → k) → τ → k) = (fun z i ↦ MvPolynomial.eval z (P i)) := by
  obtain ⟨f, hf, hOpen⟩ := exists_principal_open_invertible_strictFDeriv_polynomial P hCard
  refine ⟨f, hf, fun x y hy hxy ↦ ?_⟩
  obtain ⟨D, hD⟩ := hOpen x y hy hxy
  exact ⟨hD.toOpenPartialHomeomorph _, hD.mem_toOpenPartialHomeomorph_source,
    hxy ▸ hD.image_mem_toOpenPartialHomeomorph_target, hD.toOpenPartialHomeomorph_coe⟩

end QtSelection.LR.Horn
