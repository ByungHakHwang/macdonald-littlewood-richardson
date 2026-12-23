import QtSelection.LR.Horn.Spectra.FlagPrefixMinors
import QtSelection.LR.Horn.Spectra.PluckerTensorInvariant

/-!
# Pulling Plücker invariants back to full flag frames

The full-frame polynomial is invariant under the simultaneous left
determinant-one action. An upper triangular change of each flag frame
acts by the corresponding product of prefix determinants.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] {n d : ℕ} {r N : ι → ℕ}

/-- The repeated Plücker coordinates of specified prefixes of a tuple of
square frames. -/
def flagPrefixTensor (h : ∀ s, r s ≤ n) (N : ι → ℕ) (F : ι → Matrix (Fin n) (Fin n) ℂ) :
    PluckerTensorIndex (Fin n) r N → ℂ :=
  pluckerTensorCoordinate (fun s ↦ flagPrefixFrame (h s) (F s)) N

/-- The polynomial tuple realizing the prefix tensor on the frame entries. -/
def flagPrefixTensorPolynomial (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (x : PluckerTensorIndex (Fin n) r N) : MvPolynomial (ι × Fin n × Fin n) ℂ :=
  ∏ p : Σ s, Fin (N s), ((flagPrefixFrame (h p.1) (Matrix.of fun i j ↦ MvPolynomial.X (p.1,i,j))).submatrix
    (Set.powersetCard.ofFinEmbEquiv.symm (x p)) id).det

theorem eval_flagPrefixTensorPolynomial (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (F : ι → Matrix (Fin n) (Fin n) ℂ) (x : PluckerTensorIndex (Fin n) r N) :
    MvPolynomial.eval (fun (s,i,j) ↦ F s i j) (flagPrefixTensorPolynomial h N x) = flagPrefixTensor h N F x := by
  classical
  simp only [flagPrefixTensorPolynomial, flagPrefixTensor, pluckerTensorCoordinate, map_prod, RingHom.map_det]
  apply Finset.prod_congr rfl
  intro p _
  congr 1
  ext i j
  simp [flagPrefixFrame]

/-- A determinant-coordinate polynomial pulled back along the flag
prefix tensor map. -/
def flagPluckerPullback (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (q : MvPolynomial (PluckerTensorIndex (Fin n) r N) ℂ) : MvPolynomial (ι × Fin n × Fin n) ℂ :=
  MvPolynomial.aeval (flagPrefixTensorPolynomial h N) q

theorem eval_flagPluckerPullback (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (q : MvPolynomial (PluckerTensorIndex (Fin n) r N) ℂ) (F : ι → Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial.eval (fun (s,i,j) ↦ F s i j) (flagPluckerPullback h N q) =
      MvPolynomial.eval (flagPrefixTensor h N F) q := by
  change MvPolynomial.aeval _ (MvPolynomial.aeval _ q) = MvPolynomial.aeval (flagPrefixTensor h N F) q
  rw [MvPolynomial.comp_aeval_apply]
  exact congrArg (fun z ↦ MvPolynomial.aeval z q) (funext (eval_flagPrefixTensorPolynomial h N F))

/-- The simultaneous left determinant-one action preserves the flag
polynomial of an invariant. -/
theorem eval_flagPluckerPullback_mul_left [DecidableEq ι] (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (q : MvPolynomial (PluckerTensorIndex (Fin n) r N) ℂ)
    (hq : ∀ (G : Matrix (Fin n) (Fin n) ℂ), G.det = 1 → ∀ x,
      MvPolynomial.eval (pluckerTensorMatrix r N G *ᵥ x) q = MvPolynomial.eval x q)
    (F : ι → Matrix (Fin n) (Fin n) ℂ) (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.det = 1) :
    MvPolynomial.eval (fun (s,i,j) ↦ (G * F s) i j) (flagPluckerPullback h N q) =
      MvPolynomial.eval (fun (s,i,j) ↦ F s i j) (flagPluckerPullback h N q) := by
  rw [eval_flagPluckerPullback h N q (fun s ↦ G * F s), eval_flagPluckerPullback]
  simpa only [flagPrefixTensor, flagPrefixFrame_mul_left, ← pluckerTensorMatrix_mulVec] using
    hq G hG (flagPrefixTensor h N F)

/-- The prefix determinant character of upper triangular changes in
the frames. -/
def flagPrefixCharacter (h : ∀ s, r s ≤ n) (N : ι → ℕ) (U : ι → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∏ s, (∏ i : Fin (r s), U s (Fin.castLE (h s) i) (Fin.castLE (h s) i)) ^ N s

theorem flagPrefixTensor_mul_right (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (F U : ι → Matrix (Fin n) (Fin n) ℂ) (hU : ∀ s, (U s).IsUpperTriangular) :
    flagPrefixTensor h N (fun s ↦ F s * U s) = fun x ↦
      flagPrefixCharacter h N U * flagPrefixTensor h N F x := by
  classical
  funext x
  simp only [flagPrefixTensor, pluckerTensorCoordinate, det_flagPrefixFrame_mul_right _ _ _ (hU _),
    Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  simp only [flagPrefixCharacter, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro s _
  exact Fin.prod_const (N s) (∏ i : Fin (r s), U s (Fin.castLE (h s) i) (Fin.castLE (h s) i))

private theorem eval_mul_of_isHomogeneous {κ : Type*} {q : MvPolynomial κ ℂ} (hq : q.IsHomogeneous d)
    (c : ℂ) (x : κ → ℂ) : MvPolynomial.eval (fun i ↦ c * x i) q = c^d * MvPolynomial.eval x q := by
  classical
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hDegree : (∑ i ∈ s.support, s i) = d := by
    have h := hq (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] using h
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hDegree]
  ring

/-- A degree `d` homogeneous polynomial on Plücker tensor coordinates
has the `d`th power of the prefix character on the right. -/
theorem eval_flagPluckerPullback_mul_right (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (q : MvPolynomial (PluckerTensorIndex (Fin n) r N) ℂ) (hq : q.IsHomogeneous d)
    (F U : ι → Matrix (Fin n) (Fin n) ℂ) (hU : ∀ s, (U s).IsUpperTriangular) :
    MvPolynomial.eval (fun (s,i,j) ↦ (F s * U s) i j) (flagPluckerPullback h N q) =
      (flagPrefixCharacter h N U)^d * MvPolynomial.eval (fun (s,i,j) ↦ F s i j) (flagPluckerPullback h N q) := by
  rw [eval_flagPluckerPullback h N q (fun s ↦ F s * U s), eval_flagPluckerPullback,
    flagPrefixTensor_mul_right h N F U hU]
  exact eval_mul_of_isHomogeneous hq _ _

end QtSelection.LR.Horn
