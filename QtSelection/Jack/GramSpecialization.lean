module

public import QtSelection.Jack.Gram
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Gram determinants of the Jack form

A weighted Gram block with rational input vectors has polynomial
entries in the weight parameter. A positive rational specialization
certifies that the block is nonsingular over the rational function field.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Jack

open scoped Polynomial

variable {ι κ R : Type*} [Fintype κ] [CommRing R]

/-- A Gram block computed in coordinates where the pairing is diagonal. -/
def weightedGram (c : ι → κ → R) (w : κ → R) : Matrix ι ι R :=
  fun i j ↦ ∑ k, c i k * w k * c j k

theorem map_weightedGram {S : Type*} [CommRing S] (f : R →+* S)
    (c : ι → κ → R) (w : κ → R) :
    (weightedGram c w).map f = weightedGram (fun i k ↦ f (c i k)) (fun k ↦ f (w k)) := by
  ext i j
  simp only [Matrix.map_apply, weightedGram, map_sum, map_mul]

variable [Fintype ι] [DecidableEq ι]

theorem weightedGram_det_ne_zero_of_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c : ι → κ → K) (hc : LinearIndependent K c) (w : κ → K)
    (hw : ∀ k, 0 < w k) : (weightedGram c w).det ≠ 0 := by
  classical
  let B := (Matrix.diagonal w).toBilin'
  have hB (x y : κ → K) : B x y = ∑ i, x i * w i * y i := by
    change (Matrix.diagonal w).toBilin' x y = _
    rw [Matrix.toBilin'_apply]
    simp only [Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have heq : gramBlock B c = weightedGram c w :=
    Matrix.ext fun i j ↦ hB (c i) (c j)
  rw [← heq]
  apply gramBlock_det_ne_zero_of_pos B c hc
  intro x hx
  rw [hB]
  simp_rw [mul_right_comm _ (w _) _, ← pow_two]
  apply Finset.sum_pos'
  · intro k _
    exact mul_nonneg (sq_nonneg _) (hw k).le
  · have hex : ∃ k, x k ≠ 0 := by
      by_contra! hn
      exact hx (funext hn)
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hk) (hw k)⟩

/-- If polynomial weights have one positive rational specialization, every
Gram block on an independent rational family is a unit over the rational function field. -/
theorem weightedGram_isUnit_det_ratFunc (c : ι → κ → ℚ) (hc : LinearIndependent ℚ c)
    (w : κ → ℚ[X]) (a : ℚ) (ha : ∀ k, 0 < (w k).eval a) :
    IsUnit (weightedGram
      (fun i k ↦ algebraMap ℚ (RatFunc ℚ) (c i k))
      (fun k ↦ algebraMap ℚ[X] (RatFunc ℚ) (w k))).det := by
  let A := weightedGram (fun i k ↦ Polynomial.C (c i k)) w
  have hA : A.det ≠ 0 := by
    have hmap : (Polynomial.evalRingHom a) A.det =
        (weightedGram c (fun k ↦ (w k).eval a)).det := by
      rw [RingHom.map_det]
      change ((weightedGram (fun i k ↦ Polynomial.C (c i k)) w).map
        (Polynomial.evalRingHom a)).det = _
      rw [map_weightedGram]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
    intro hz
    have h := weightedGram_det_ne_zero_of_pos c hc (fun k ↦ (w k).eval a) ha
    rw [hz, map_zero] at hmap
    exact h hmap.symm
  rw [isUnit_iff_ne_zero]
  have hmap : algebraMap ℚ[X] (RatFunc ℚ) A.det =
      (weightedGram (fun i k ↦ algebraMap ℚ (RatFunc ℚ) (c i k))
        (fun k ↦ algebraMap ℚ[X] (RatFunc ℚ) (w k))).det := by
    rw [RingHom.map_det]
    change ((weightedGram (fun i k ↦ Polynomial.C (c i k)) w).map
      (algebraMap ℚ[X] (RatFunc ℚ))).det = _
    rw [map_weightedGram]
    congr 2
    funext i k
    rw [RatFunc.algebraMap_C]
    exact DFunLike.congr_fun (Subsingleton.elim RatFunc.C (algebraMap ℚ (RatFunc ℚ))) _
  rw [← hmap]
  exact RatFunc.algebraMap_ne_zero hA

end QtSelection.Jack
