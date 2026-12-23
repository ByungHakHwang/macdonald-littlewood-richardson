import QtSelection.LR.Horn.Spectra.FlagPluckerSemiInvariant

/-!
# Graded products of flag prefix minors

A degree-`d` polynomial in repeated Plücker tensor coordinates expands
into products using each prefix exactly `d` times its repetition count.
The products can be evaluated in the entries of one full frame per flag.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The abstract variables are the maximal minors of the prescribed
column prefixes of the flag frames. -/
abbrev FlagPrefixMinorIndex (ι : Type*) (n : ℕ) (r : ι → ℕ) :=
  Σ s : ι, Set.powersetCard (Fin n) (r s)

/-- Each prefix minor contributes one to the multiplicity of its own
prefix. -/
def flagPrefixMinorWeight {r : ι → ℕ} (x : FlagPrefixMinorIndex ι n r) : ι → ℕ :=
  fun s ↦ if x.1 = s then 1 else 0

/-- Leave each prefix minor in a repeated tensor coordinate as a formal
variable. -/
def abstractFlagPrefixTensor {r : ι → ℕ} (N : ι → ℕ) (x : PluckerTensorIndex (Fin n) r N) :
    MvPolynomial (FlagPrefixMinorIndex ι n r) ℂ :=
  ∏ p : Σ s, Fin (N s), MvPolynomial.X ⟨p.1, x p⟩

theorem abstractFlagPrefixTensor_weight {r : ι → ℕ} (N : ι → ℕ) (x : PluckerTensorIndex (Fin n) r N) :
    (abstractFlagPrefixTensor N x).IsWeightedHomogeneous flagPrefixMinorWeight N := by
  classical
  have hWeight : (∑ p : Σ s, Fin (N s), flagPrefixMinorWeight (⟨p.1, x p⟩ : FlagPrefixMinorIndex ι n r)) = N := by
    funext s
    simp only [Finset.sum_apply, Fintype.sum_sigma, flagPrefixMinorWeight]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  unfold abstractFlagPrefixTensor
  have hProd := MvPolynomial.IsWeightedHomogeneous.prod (w := flagPrefixMinorWeight) Finset.univ
    (fun p : Σ s, Fin (N s) ↦ (MvPolynomial.X ⟨p.1,x p⟩ : MvPolynomial (FlagPrefixMinorIndex ι n r) ℂ))
    (fun p ↦ flagPrefixMinorWeight (⟨p.1,x p⟩ : FlagPrefixMinorIndex ι n r))
    (fun p _ ↦ MvPolynomial.isWeightedHomogeneous_X _ _ _)
  exact Eq.mp (congrArg (fun w ↦ MvPolynomial.IsWeightedHomogeneous flagPrefixMinorWeight _ w) hWeight) hProd

omit [Fintype ι] [DecidableEq ι] in
private theorem isWeightedHomogeneous_of_totalDegree_substitution {σ : Type*} {w : σ → ι → ℕ}
    {q : MvPolynomial κ ℂ} {d : ℕ} (hq : q.IsHomogeneous d) (N : ι → ℕ)
    (f : κ → MvPolynomial σ ℂ) (hf : ∀ x, (f x).IsWeightedHomogeneous w N) :
    (MvPolynomial.aeval f q).IsWeightedHomogeneous w (d • N) := by
  classical
  rw [q.as_sum, map_sum]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro s hs
  rw [MvPolynomial.aeval_monomial]
  change (MvPolynomial.C (q.coeff s) * _).IsWeightedHomogeneous w _
  apply MvPolynomial.IsWeightedHomogeneous.C_mul
  have hDeg := hq (MvPolynomial.mem_support_iff.mp hs)
  have hDeg' : (∑ x ∈ s.support, s x) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] using hDeg
  have hWeight : (∑ x ∈ s.support, s x • N) = d • N := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply]
    change (∑ x ∈ s.support, s x * N i) = d * N i
    rw [← Finset.sum_mul, hDeg']
  change (∏ x ∈ s.support, f x ^ s x).IsWeightedHomogeneous w _
  rw [← hWeight]
  exact MvPolynomial.IsWeightedHomogeneous.prod _ _ _ (fun x _ ↦ (hf x).pow _)

/-- Substituting the abstract tensor coordinates into a degree-`d`
polynomial gives the exact prefix multidegree `d • N`. -/
theorem abstractFlagPrefixTensorPullback_weight {r : ι → ℕ} (N : ι → ℕ)
    {q : MvPolynomial (PluckerTensorIndex (Fin n) r N) ℂ} {d : ℕ} (hq : q.IsHomogeneous d) :
    (MvPolynomial.aeval (abstractFlagPrefixTensor N) q).IsWeightedHomogeneous flagPrefixMinorWeight (d • N) :=
  isWeightedHomogeneous_of_totalDegree_substitution hq N _ (abstractFlagPrefixTensor_weight N)

/-- Evaluate one prefix-maximal minor in the variables of the full
flag frame that supplied it. -/
def flagPrefixMinorPolynomial {σ : Type*} {r : ι → ℕ} (h : ∀ s, r s ≤ n) (idFlag : ι → σ)
    (x : FlagPrefixMinorIndex ι n r) : MvPolynomial (σ × Fin n × Fin n) ℂ :=
  ((flagPrefixFrame (h x.1) (Matrix.of fun i j ↦ MvPolynomial.X (idFlag x.1,i,j))).submatrix
    (Set.powersetCard.ofFinEmbEquiv.symm x.2) id).det

omit [DecidableEq ι] in
private theorem eval_abstractFlagPrefixTensor_id {r : ι → ℕ} (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (x : PluckerTensorIndex (Fin n) r N) :
    MvPolynomial.aeval (flagPrefixMinorPolynomial h id) (abstractFlagPrefixTensor N x) =
      flagPrefixTensorPolynomial h N x := by
  simp [abstractFlagPrefixTensor, flagPrefixMinorPolynomial, flagPrefixTensorPolynomial]

/-- Actual weighted products of prefix minors, allowing different
prefixes of the same full frame. -/
def flagPrefixMinorProductSpace {σ : Type*} {r : ι → ℕ} (h : ∀ s, r s ≤ n) (idFlag : ι → σ)
    (N : ι → ℕ) : Submodule ℂ (MvPolynomial (σ × Fin n × Fin n) ℂ) :=
  (MvPolynomial.weightedHomogeneousSubmodule ℂ flagPrefixMinorWeight N).map
    (MvPolynomial.aeval (flagPrefixMinorPolynomial h idFlag)).toLinearMap

/-- Each homogeneous Plücker polynomial pulls back into the actual
graded space of prefix-minor products. -/
theorem flagPluckerPullback_mem_flagPrefixMinorProductSpace {r : ι → ℕ} (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    {q : MvPolynomial (PluckerTensorIndex (Fin n) r N) ℂ} {d : ℕ} (hq : q.IsHomogeneous d) :
    flagPluckerPullback h N q ∈ flagPrefixMinorProductSpace h id (d • N) := by
  refine ⟨MvPolynomial.aeval (abstractFlagPrefixTensor N) q, abstractFlagPrefixTensorPullback_weight N hq, ?_⟩
  change MvPolynomial.aeval _ (MvPolynomial.aeval _ q) = MvPolynomial.aeval _ q
  rw [MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f ↦ MvPolynomial.aeval f q) (funext (eval_abstractFlagPrefixTensor_id h N))

end QtSelection.LR.Horn
