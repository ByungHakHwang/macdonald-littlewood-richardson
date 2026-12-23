import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.MatrixContainment

/-!
# Normalizing two commuting matrices with a cyclic word frame

The word frame and the conjugating matrices are retained so that two
normalized points can share an intertwiner.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart MonomialChart.Representable

variable {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι A

/-- The matrix whose columns are the specified words applied to the cyclic vector. -/
def wordFrame (e : ι → ℕ × ℕ) (X Y : Mat) (v : ι → A) : Mat :=
  Matrix.of fun i j ↦ ((X ^ (e j).1 * Y ^ (e j).2) *ᵥ v) i

theorem wordFrame_map (f : A →+* B) (e : ι → ℕ × ℕ) (X Y : Mat) (v : ι → A) :
    (wordFrame e X Y v).map f = wordFrame e (X.map f) (Y.map f) (f ∘ v) := by
  ext i j
  change f (((X ^ (e j).1 * Y ^ (e j).2) *ᵥ v) i) = _
  rw [f.map_mulVec]
  change (f.mapMatrix (X ^ (e j).1 * Y ^ (e j).2) *ᵥ (f ∘ v)) i = _
  rw [map_mul, map_pow, map_pow]
  rfl

theorem wordFrame_point {e : ι → ℕ × ℕ} (P : MatrixPoint A e) :
    wordFrame e P.x P.y P.vector = 1 := by
  ext i j
  change ((P.x ^ (e j).1 * P.y ^ (e j).2) *ᵥ P.vector) i = _
  rw [P.word_eq, Matrix.one_apply, Pi.single_apply]

/-- Conjugation to the frame with columns given by the unit matrix `U`. -/
def frameConjugation (U : Matˣ) : Mat →* Mat where
  toFun X := (↑U⁻¹ : Mat) * X * (↑U : Mat)
  map_one' := by simp
  map_mul' X Y := by
    simp only [mul_assoc]
    rw [← mul_assoc (↑U : Mat) (↑U⁻¹ : Mat), Units.mul_inv, one_mul]

theorem frameConjugation_apply (U : Matˣ) (X : Mat) :
    frameConjugation U X = (↑U⁻¹ : Mat) * X * (↑U : Mat) := rfl

theorem frameConjugation_mulVec (U : Matˣ) (X : Mat) (v : ι → A) :
    frameConjugation U X *ᵥ v = (↑U⁻¹ : Mat) *ᵥ (X *ᵥ ((↑U : Mat) *ᵥ v)) := by
  simp only [frameConjugation_apply, Matrix.mulVec_mulVec, mul_assoc]

/-- A word evaluated on a conjugate pair is transported by the same frame. -/
theorem frameConjugation_word_mulVec (U : Matˣ) (X Y : Mat) (w : ℕ × ℕ) (v : ι → A) :
    ((frameConjugation U X) ^ w.1 * (frameConjugation U Y) ^ w.2) *ᵥ
      ((↑U⁻¹ : Mat) *ᵥ v) =
      (↑U⁻¹ : Mat) *ᵥ ((X ^ w.1 * Y ^ w.2) *ᵥ v) := by
  rw [← map_pow, ← map_pow, ← map_mul, frameConjugation_mulVec,
    Matrix.mulVec_mulVec v (↑U : Mat) (↑U⁻¹ : Mat), Units.mul_inv, Matrix.one_mulVec]

theorem frameConjugation_inv_trans (U : Matˣ) (X : Mat) :
    frameConjugation U⁻¹ (frameConjugation U X) = X := by
  simp only [frameConjugation_apply, inv_inv, mul_assoc, Units.mul_inv, mul_one]
  rw [← mul_assoc, Units.mul_inv, one_mul]

theorem frameConjugation_inv_symm (U : Matˣ) (X : Mat) :
    frameConjugation U (frameConjugation U⁻¹ X) = X := by
  simpa only [inv_inv] using frameConjugation_inv_trans U⁻¹ X

theorem frameConjugation_map (f : A →+* B) (U : Matˣ) (X : Mat) :
    (frameConjugation U X).map f = frameConjugation (Units.map f.mapMatrix.toMonoidHom U) (X.map f) := by
  change f.mapMatrix ((↑U⁻¹ : Mat) * X * (↑U : Mat)) = _
  rw [map_mul, map_mul]
  rfl

/-- Reexpress the operators and vector in the given cyclic word frame. -/
def normalizePoint (e : ι → ℕ × ℕ) (X Y : Mat) (v : ι → A) (h : Commute X Y)
    (U : Matˣ) (hU : (U : Mat) = wordFrame e X Y v) : MatrixPoint A e where
  x := frameConjugation U X
  y := frameConjugation U Y
  vector := (↑U⁻¹ : Mat) *ᵥ v
  commute := h.map (frameConjugation U)
  word_eq j := by
    rw [← map_pow, ← map_pow, ← map_mul]
    let W := X ^ (e j).1 * Y ^ (e j).2
    change ((↑U⁻¹ : Mat) * W * (↑U : Mat)) *ᵥ ((↑U⁻¹ : Mat) *ᵥ v) = Pi.single j 1
    rw [Matrix.mulVec_mulVec, mul_assoc ((↑U⁻¹ : Mat) * W),
      Units.mul_inv, mul_one, ← Matrix.mulVec_mulVec]
    have hcol : W *ᵥ v = (↑U : Mat) *ᵥ Pi.single j 1 := by
      rw [Matrix.mulVec_single_one, hU]
      rfl
    rw [hcol, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- Normalization above a specified chart point has that point as reduction. -/
theorem normalizePoint_map_eq (f : A →+* B) {e : ι → ℕ × ℕ} (P : MatrixPoint B e)
    (X Y : Mat) (v : ι → A) (h : Commute X Y)
    (U : Matˣ) (hU : (U : Mat) = wordFrame e X Y v)
    (hx : X.map f = P.x) (hy : Y.map f = P.y) (hv : f ∘ v = P.vector) :
    (normalizePoint e X Y v h U hU).map f = P := by
  have hu₁ : f.mapMatrix (↑U : Mat) = 1 := by
    rw [hU, show f.mapMatrix (wordFrame e X Y v) = (wordFrame e X Y v).map f from rfl,
      wordFrame_map, hx, hy, hv, wordFrame_point]
  have hu₂ : f.mapMatrix (↑U⁻¹ : Mat) = 1 := by
    have hh := congrArg f.mapMatrix U.inv_mul
    rw [map_mul, hu₁, mul_one, map_one] at hh
    exact hh
  apply MatrixPoint.ext_data
  · change f.mapMatrix ((↑U⁻¹ : Mat) * X * (↑U : Mat)) = P.x
    rw [map_mul, map_mul, hu₁, hu₂, one_mul, mul_one]
    exact hx
  · change f.mapMatrix ((↑U⁻¹ : Mat) * Y * (↑U : Mat)) = P.y
    rw [map_mul, map_mul, hu₁, hu₂, one_mul, mul_one]
    exact hy
  · funext i
    change f (((↑U⁻¹ : Mat) *ᵥ v) i) = P.vector i
    rw [f.map_mulVec]
    change (f.mapMatrix (↑U⁻¹ : Mat) *ᵥ (f ∘ v)) i = _
    rw [hu₂, Matrix.one_mulVec, hv]

end QtSelection.Geometry.NestedCommutator
