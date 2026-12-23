import Mathlib.Data.Matrix.Basis

/-!
# Linear correction of matrix obstructions over square-zero extensions
-/

namespace QtSelection.Geometry.TraceBridge

variable {A B ι κ P Q : Type*} [CommRing A] [CommRing B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module B Q]

/-- If a matrix obstruction has entries in a square-zero kernel and is fixed
by a linear operator whose reduction lands in the image of the reduced
equation, it has a solution in the kernel of the domain reduction. -/
theorem exists_squareZero_linear_correction (f : A →+* B)
    (hSq : ∀ a b : A, f a = 0 → f b = 0 → a * b = 0)
    (red : P →ₛₗ[f] Q) (hRed : Function.Surjective red)
    (μ : P →ₗ[A] Matrix ι κ A) (μ' : Q →ₗ[B] Matrix ι κ B)
    (T : Matrix ι κ A →ₗ[A] Matrix ι κ A) (T' : Matrix ι κ B →ₗ[B] Matrix ι κ B)
    (hμ : ∀ p, (μ p).map f = μ' (red p)) (hT : ∀ D, (T D).map f = T' (D.map f))
    (hImage : ∀ D, T' D ∈ LinearMap.range μ')
    (C : Matrix ι κ A) (hC : C.map f = 0) (hFix : T C = C) :
    ∃ p, red p = 0 ∧ μ p = C := by
  let U (i : ι) (j : κ) : Matrix ι κ A := Matrix.single i j 1
  have hLift (i : ι) (j : κ) : ∃ p, μ' (red p) = T' ((U i j).map f) := by
    obtain ⟨q, hq⟩ := hImage ((U i j).map f)
    obtain ⟨p, rfl⟩ := hRed q
    exact ⟨p, hq⟩
  choose V hV using hLift
  have hCoeff (i : ι) (j : κ) : f (C i j) = 0 := congrFun (congrFun hC i) j
  let p := ∑ i, ∑ j, C i j • V i j
  refine ⟨p, ?_, ?_⟩
  · simp only [p, map_sum, map_smulₛₗ, hCoeff, zero_smul, Finset.sum_const_zero]
  have hTerm (i : ι) (j : κ) : C i j • μ (V i j) = C i j • T (U i j) := by
    have hEq : (μ (V i j)).map f = (T (U i j)).map f := by rw [hμ, hT, hV]
    rw [← sub_eq_zero, ← smul_sub]
    ext a b
    apply hSq _ _ (hCoeff i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero]
    exact congrFun (congrFun hEq a) b
  calc
    μ p = ∑ i, ∑ j, C i j • μ (V i j) := by simp only [p, map_sum, map_smul]
    _ = ∑ i, ∑ j, C i j • T (U i j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hTerm i j
    _ = T C := by
      simp_rw [← map_smul, ← map_sum]
      congr 1
      simpa only [U, Matrix.smul_single, smul_eq_mul, mul_one] using
        (Matrix.matrix_eq_sum_single C).symm
    _ = C := hFix

/-- Products of matrices with entries in the square-zero kernel vanish. -/
theorem matrix_mul_eq_zero_of_map_eq_zero {A B ι κ η : Type*} [CommRing A] [CommRing B]
    [Fintype κ] (f : A →+* B)
    (hSq : ∀ a b : A, f a = 0 → f b = 0 → a * b = 0)
    {X : Matrix ι κ A} {Y : Matrix κ η A} (hX : X.map f = 0) (hY : Y.map f = 0) : X * Y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ ↦
    hSq _ _ (congrFun (congrFun hX i) k) (congrFun (congrFun hY k) j)

end QtSelection.Geometry.TraceBridge
