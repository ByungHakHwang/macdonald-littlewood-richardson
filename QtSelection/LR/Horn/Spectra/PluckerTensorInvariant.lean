import QtSelection.LR.Horn.Spectra.InvariantOrbitPolynomial
import QtSelection.LR.Horn.Spectra.PluckerTensorOrbitConstructible
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous invariants of determinant-one tensor orbits

An orbit whose algebraic closure excludes the origin admits a
positive-degree homogeneous invariant that is nonzero at its base point.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace QtSelection.LR.Horn

private def matrixLinearVariable {K : Type*} [Fintype K] (A : Matrix K K ℂ) (i : K) :
    MvPolynomial K ℂ := ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j

private theorem eval_bind_matrixLinearVariable {K : Type*} [Fintype K] (A : Matrix K K ℂ)
    (x : K → ℂ) (q : MvPolynomial K ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ (matrixLinearVariable A) q) =
      MvPolynomial.eval (A *ᵥ x) q := by
  change MvPolynomial.aeval x (MvPolynomial.bind₁ (matrixLinearVariable A) q) =
    MvPolynomial.aeval (A *ᵥ x) q
  rw [MvPolynomial.aeval_bind₁]
  apply congrArg (fun (g : K → ℂ) ↦ MvPolynomial.aeval g q)
  funext i
  simp only [matrixLinearVariable, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.mulVec, dotProduct]
  rfl

private theorem bind_matrixLinearVariable_isHomogeneous {K : Type*} [Fintype K]
    (A : Matrix K K ℂ) {n : ℕ} {q : MvPolynomial K ℂ} (hq : q.IsHomogeneous n) :
    (MvPolynomial.bind₁ (matrixLinearVariable A) q).IsHomogeneous n := by
  have hVariable (i : K) : (matrixLinearVariable A i).IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact (MvPolynomial.isHomogeneous_C K (A i j)).mul (MvPolynomial.isHomogeneous_X ℂ j)
  simpa only [MvPolynomial.bind₁, one_mul] using hq.aeval (matrixLinearVariable A) hVariable

/-- Each homogeneous component of a polynomial invariant under a matrix
is invariant under that same matrix. -/
theorem homogeneousComponent_invariant_of_matrix_invariant {K : Type*} [Fintype K]
    (A : Matrix K K ℂ) (q : MvPolynomial K ℂ) (n : ℕ)
    (hn : n ≤ q.totalDegree) (hq : ∀ x, MvPolynomial.eval (A *ᵥ x) q = MvPolynomial.eval x q) :
    ∀ x, MvPolynomial.eval (A *ᵥ x) (MvPolynomial.homogeneousComponent n q) =
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent n q) := by
  let b := MvPolynomial.bind₁ (matrixLinearVariable A)
  have hb : b q = q := MvPolynomial.funext fun x ↦
    (eval_bind_matrixLinearVariable A x q).trans (hq x)
  have hSum := congrArg b (MvPolynomial.sum_homogeneousComponent q)
  change b (∑ i ∈ Finset.range (q.totalDegree + 1), MvPolynomial.homogeneousComponent i q) = b q at hSum
  rw [map_sum, hb] at hSum
  have hComp := congrArg (MvPolynomial.homogeneousComponent n) hSum
  rw [map_sum] at hComp
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))] at hComp
  · have he := MvPolynomial.homogeneousComponent_eq_self (bind_matrixLinearVariable_isHomogeneous A
      (MvPolynomial.homogeneousComponent_isHomogeneous n q))
    rw [show MvPolynomial.homogeneousComponent n (b (MvPolynomial.homogeneousComponent n q)) =
        b (MvPolynomial.homogeneousComponent n q) from he] at hComp
    intro x
    rw [← eval_bind_matrixLinearVariable, show MvPolynomial.bind₁ (matrixLinearVariable A)
      (MvPolynomial.homogeneousComponent n q) = _ from hComp]
  · intro i _ hi
    have hx := bind_matrixLinearVariable_isHomogeneous A (MvPolynomial.homogeneousComponent_isHomogeneous i q)
    rw [MvPolynomial.homogeneousComponent_of_mem hx, ite_eq_right hi.symm]

variable {m ι : Type*} [Fintype m] [LinearOrder m] [Fintype ι] [DecidableEq ι]

/-- The algebraic orbit in determinant coordinates of complex determinant-one matrices. -/
def pluckerTensorOrbit (r N : ι → ℕ) (v : PluckerTensorIndex m r N → ℂ) :
    Set (PluckerTensorIndex m r N → ℂ) :=
  {z | ∃ G : Matrix m m ℂ, G.det = 1 ∧ pluckerTensorMatrix r N G *ᵥ v = z}

/-- If zero is excluded from the algebraic closure of the determinant-one
orbit, a positive-degree homogeneous invariant is nonzero at the tensor. -/
theorem exists_homogeneous_pluckerTensorInvariant_of_origin_notin_algebraicClosure
    (r N : ι → ℕ) (v : PluckerTensorIndex m r N → ℂ)
    (hZero : 0 ∉ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (pluckerTensorOrbit r N v))) :
    ∃ d : ℕ, 0 < d ∧ ∃ q : MvPolynomial (PluckerTensorIndex m r N) ℂ,
      q.IsHomogeneous d ∧ MvPolynomial.eval v q ≠ 0 ∧
        ∀ (G : Matrix m m ℂ), G.det = 1 → ∀ x,
          MvPolynomial.eval (pluckerTensorMatrix r N G *ᵥ x) q = MvPolynomial.eval x q := by
  classical
  let K := PluckerTensorIndex m r N
  simp only [MvPolynomial.mem_zeroLocus_iff, not_forall] at hZero
  obtain ⟨p, hp, hp0⟩ := hZero
  change MvPolynomial.eval (0 : K → ℂ) p ≠ 0 at hp0
  let p' := 1 - MvPolynomial.C ((MvPolynomial.eval 0 p)⁻¹) * p
  have hp'0 : MvPolynomial.eval (0 : K → ℂ) p' = 0 := by
    simp only [p', map_sub, map_one, map_mul, MvPolynomial.eval_C, inv_mul_cancel₀ hp0, sub_self]
  let ρ : Matrix.SpecialLinearGroup m ℂ →* Matrix K K ℂ :=
    { toFun := fun G ↦ pluckerTensorMatrix r N G.val
      map_one' := pluckerTensorMatrix_one r N
      map_mul' := fun G H ↦ pluckerTensorMatrix_mul r N G.val H.val }
  let adj (G : Matrix.SpecialLinearGroup m ℂ) : Matrix.SpecialLinearGroup m ℂ :=
    ⟨G.valᴴ, by rw [Matrix.det_conjTranspose, G.property, star_one]⟩
  have hAdj (G : Matrix.SpecialLinearGroup m ℂ) : ρ (adj G) = (ρ G)ᴴ :=
    pluckerTensorMatrix_conjTranspose r N G.val
  have hp' (G : Matrix.SpecialLinearGroup m ℂ) : MvPolynomial.eval (ρ G *ᵥ v) p' = 1 := by
    have hOrbit : ρ G *ᵥ v ∈ pluckerTensorOrbit r N v := ⟨G.val, G.property, rfl⟩
    have hEval : MvPolynomial.eval (ρ G *ᵥ v) p = 0 :=
      MvPolynomial.mem_vanishingIdeal_iff.mp hp _ hOrbit
    simp only [p', map_sub, map_one, map_mul, MvPolynomial.eval_C, hEval, mul_zero, sub_zero]
  obtain ⟨q, hq0, hqv, hInv⟩ := exists_invariant_polynomial_of_orbit_separator ρ adj hAdj v p' hp'0 hp'
  obtain ⟨d, hd, hNonzero⟩ : ∃ d ∈ Finset.range (q.totalDegree + 1),
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent d q) ≠ 0 := by
    by_contra! hAll
    have hs := congrArg (MvPolynomial.eval v) (MvPolynomial.sum_homogeneousComponent q)
    rw [map_sum, Finset.sum_eq_zero hAll, hqv] at hs
    exact zero_ne_one hs
  have hPos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hd0
    have hCoeff : q.coeff 0 = 0 := by
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, hq0]
    exact hNonzero (by simp only [hd0, MvPolynomial.homogeneousComponent_zero, MvPolynomial.eval_C, hCoeff])
  refine ⟨d, hPos, MvPolynomial.homogeneousComponent d q,
    MvPolynomial.homogeneousComponent_isHomogeneous d q, hNonzero, ?_⟩
  intro G hG
  exact homogeneousComponent_invariant_of_matrix_invariant (pluckerTensorMatrix r N G) q d
    (Nat.le_of_lt_succ (Finset.mem_range.mp hd)) (hInv ⟨G, hG⟩)

end QtSelection.LR.Horn
