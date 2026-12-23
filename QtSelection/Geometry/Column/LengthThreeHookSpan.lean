import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

/-!
# Six generators for the ordered length-three hook algebra

The trace sums eliminate the third pair of coordinates. The quadratic
relations at each label and one oriented determinant then reduce every
monomial to the six indicated elements.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.Column

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- One scalar, four coordinates, and the oriented determinant. -/
def lengthThreeHookGenerators (a : Fin 3 → Bool → A) : Fin 6 → A :=
  ![1, a 0 false, a 0 true, a 1 false, a 1 true, a 0 false * a 1 true - a 1 false * a 0 true]

variable [Algebra ℚ R]

/-- Suppose the coordinate traces are scalars and every same-label product is
an affine linear combination of the two coordinates at that label. Every
polynomial in the labelled variables evaluates into the six-generator span. -/
theorem lengthThreeHook_aeval_mem_span (a : Fin 3 → Bool → A) (s : Bool → R)
    (hTrace : ∀ b, a 0 b + a 1 b + a 2 b = algebraMap R A (s b))
    (hProd : ∀ i b c, ∃ r x y : R,
      a i b * a i c = algebraMap R A r + x • a i false + y • a i true)
    (p : MvPolynomial (Fin 3 × Bool) R) :
    MvPolynomial.aeval (fun k : Fin 3 × Bool ↦ a k.1 k.2) p ∈
      Submodule.span R (Set.range (lengthThreeHookGenerators a)) := by
  let M := Submodule.span R (Set.range (lengthThreeHookGenerators a))
  let d := a 0 false * a 1 true - a 1 false * a 0 true
  have hGen (j : Fin 6) : lengthThreeHookGenerators a j ∈ M :=
    Submodule.subset_span (Set.mem_range_self j)
  have hOne : (1 : A) ∈ M := hGen 0
  have hD : d ∈ M := hGen 5
  have hZero (b : Bool) : a 0 b ∈ M := by
    cases b
    · exact hGen 1
    · exact hGen 2
  have hOneLabel (b : Bool) : a 1 b ∈ M := by
    cases b
    · exact hGen 3
    · exact hGen 4
  have hScalar (r : R) : algebraMap R A r ∈ M := by
    simpa only [Algebra.smul_def, mul_one] using M.smul_mem r hOne
  have hScalarMul (r : R) {z : A} (hz : z ∈ M) : algebraMap R A r * z ∈ M := by
    rw [← Algebra.smul_def]
    exact M.smul_mem r hz
  have hThird (b : Bool) : a 2 b = algebraMap R A (s b) - a 0 b - a 1 b := by
    linear_combination hTrace b
  have hCoord (i : Fin 3) (b : Bool) : a i b ∈ M := by
    fin_cases i
    · exact hZero b
    · exact hOneLabel b
    · change a 2 b ∈ M
      rw [hThird]
      exact M.sub_mem (M.sub_mem (hScalar _) (hZero _)) (hOneLabel _)
  have hSame (i : Fin 3) (b c : Bool) : a i b * a i c ∈ M := by
    obtain ⟨r, x, y, h⟩ := hProd i b c
    rw [h]
    exact M.add_mem (M.add_mem (hScalar r) (M.smul_mem x (hCoord i false))) (M.smul_mem y (hCoord i true))
  have hSym (b c : Bool) : a 0 b * a 1 c + a 1 b * a 0 c ∈ M := by
    have ht (e : Bool) : a 0 e + a 1 e = algebraMap R A (s e) - a 2 e :=
      eq_sub_of_add_eq (hTrace e)
    have hh : (a 0 b + a 1 b) * (a 0 c + a 1 c) ∈ M := by
      rw [ht b, ht c]
      simp only [sub_mul, mul_sub, ← map_mul]
      have hb' : a 2 b * algebraMap R A (s c) ∈ M := by
        rw [mul_comm]
        exact hScalarMul (s c) (hCoord 2 b)
      exact M.sub_mem (M.sub_mem (hScalar _) hb')
        (M.sub_mem (hScalarMul (s b) (hCoord 2 c)) (hSame 2 b c))
    rw [show a 0 b * a 1 c + a 1 b * a 0 c =
      (a 0 b + a 1 b) * (a 0 c + a 1 c) - a 0 b * a 0 c - a 1 b * a 1 c by ring]
    exact M.sub_mem (M.sub_mem hh (hSame 0 b c)) (hSame 1 b c)
  have hAnti (b c : Bool) : a 0 b * a 1 c - a 1 b * a 0 c ∈ M := by
    cases b <;> cases c
    · rw [mul_comm (a 1 false), sub_self]
      exact M.zero_mem
    · exact hD
    · convert M.neg_mem hD using 1
      dsimp [d]
      ring
    · rw [mul_comm (a 1 true), sub_self]
      exact M.zero_mem
  have hCross (b c : Bool) : a 0 b * a 1 c ∈ M := by
    have hs := M.add_mem (hSym b c) (hAnti b c)
    rw [show (a 0 b * a 1 c + a 1 b * a 0 c) + (a 0 b * a 1 c - a 1 b * a 0 c) =
      a 0 b * a 1 c + a 0 b * a 1 c by ring] at hs
    let half := algebraMap ℚ R (1 / 2)
    have he : half + half = 1 := by
      dsimp [half]
      rw [← map_add]
      norm_num
    have hl := M.smul_mem half hs
    rwa [smul_add, ← add_smul, he, one_smul] at hl
  have hCross' (b c : Bool) : a 1 b * a 0 c ∈ M := by
    rw [mul_comm]
    exact hCross c b
  have hMultiplyAffine (z : A) (i : Fin 3) (hz : z ∈ M)
      (hx : z * a i false ∈ M) (hy : z * a i true ∈ M) (b c : Bool) :
      z * (a i b * a i c) ∈ M := by
    obtain ⟨r, x, y, h⟩ := hProd i b c
    rw [h, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      mul_comm z (algebraMap R A r)]
    exact M.add_mem (M.add_mem (hScalarMul r hz) (M.smul_mem x hx)) (M.smul_mem y hy)
  have hZeroDet (b : Bool) : a 0 b * d ∈ M := by
    change a 0 b * (a 0 false * a 1 true - a 1 false * a 0 true) ∈ M
    rw [show a 0 b * (a 0 false * a 1 true - a 1 false * a 0 true) =
      a 1 true * (a 0 b * a 0 false) - a 1 false * (a 0 b * a 0 true) by ring]
    exact M.sub_mem
      (hMultiplyAffine _ 0 (hOneLabel _) (hCross' _ _) (hCross' _ _) b false)
      (hMultiplyAffine _ 0 (hOneLabel _) (hCross' _ _) (hCross' _ _) b true)
  have hOneDet (b : Bool) : a 1 b * d ∈ M := by
    change a 1 b * (a 0 false * a 1 true - a 1 false * a 0 true) ∈ M
    rw [show a 1 b * (a 0 false * a 1 true - a 1 false * a 0 true) =
      a 0 false * (a 1 b * a 1 true) - a 0 true * (a 1 b * a 1 false) by ring]
    exact M.sub_mem
      (hMultiplyAffine _ 1 (hZero _) (hCross _ _) (hCross _ _) b true)
      (hMultiplyAffine _ 1 (hZero _) (hCross _ _) (hCross _ _) b false)
  have hStable (z : A) (hz : ∀ j, z * lengthThreeHookGenerators a j ∈ M) {w} (hw : w ∈ M) :
      z * w ∈ M :=
    (Submodule.span_le (p := M.comap (LinearMap.mulLeft R z))).mpr
      (by rintro _ ⟨j, rfl⟩; exact hz j) hw
  have hStableZero (b : Bool) {w} (hw : w ∈ M) : a 0 b * w ∈ M := by
    refine hStable _ (fun j ↦ ?_) hw
    fin_cases j
    · change a 0 b * 1 ∈ M; rw [mul_one]; exact hZero b
    · exact hSame 0 b false
    · exact hSame 0 b true
    · exact hCross b false
    · exact hCross b true
    · exact hZeroDet b
  have hStableOne (b : Bool) {w} (hw : w ∈ M) : a 1 b * w ∈ M := by
    refine hStable _ (fun j ↦ ?_) hw
    fin_cases j
    · change a 1 b * 1 ∈ M; rw [mul_one]; exact hOneLabel b
    · exact hCross' b false
    · exact hCross' b true
    · exact hSame 1 b false
    · exact hSame 1 b true
    · exact hOneDet b
  have hStableCoord (i : Fin 3) (b : Bool) {w} (hw : w ∈ M) : a i b * w ∈ M := by
    fin_cases i
    · exact hStableZero b hw
    · exact hStableOne b hw
    · change a 2 b * w ∈ M
      rw [hThird, sub_mul, sub_mul]
      exact M.sub_mem (M.sub_mem (hScalarMul _ hw) (hStableZero b hw)) (hStableOne b hw)
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact hScalar r
  | add p q hp hq => rw [map_add]; exact M.add_mem hp hq
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.aeval_X, mul_comm]
    exact hStableCoord k.1 k.2 hp

end QtSelection.Geometry.Column
