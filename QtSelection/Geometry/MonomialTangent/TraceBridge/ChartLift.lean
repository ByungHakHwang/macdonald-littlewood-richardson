import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CyclicFrame
import QtSelection.Geometry.MonomialChart.Representable

/-!
# Recovering a chart point from commuting matrix lifts

The lifted word vectors are the columns of a frame matrix that reduces to
the identity. Over a square-zero extension this matrix is invertible.
Transport of the two lifted operators and vector to that frame then
preserves the commuting equations and restores the word equations.
-/

namespace QtSelection.Geometry.MonomialChart.Representable

open Matrix

open scoped Matrix

variable {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]

/-- Commuting lifts of the two matrices of a chart point determine a lift
of the whole chart point over a surjective square-zero extension. -/
theorem MatrixPoint.exists_lift_of_commuting_lifts {exponents : ι → ℕ × ℕ}
    (f : A →+* B) (hSurj : Function.Surjective f)
    (hSq : ∀ a b : A, f a = 0 → f b = 0 → a * b = 0)
    (P : MatrixPoint B exponents) (X Y : Matrix ι ι A)
    (hX : X.map f = P.x) (hY : Y.map f = P.y) (hXY : Commute X Y) :
    ∃ Q : MatrixPoint A exponents, Q.map f = P := by
  choose z hz using fun i : ι ↦ hSurj (P.vector i)
  have hz' : f ∘ z = P.vector := funext hz
  let W (j : ι) := X ^ (exponents j).1 * Y ^ (exponents j).2
  let U : Matrix ι ι A := fun i j ↦ (W j *ᵥ z) i
  have hU : f.mapMatrix U = 1 := by
    ext i j
    change f ((W j *ᵥ z) i) = _
    rw [f.map_mulVec, hz']
    change (f.mapMatrix (X ^ (exponents j).1 * Y ^ (exponents j).2) *ᵥ P.vector) i = _
    simp only [map_mul, map_pow]
    rw [show f.mapMatrix X = P.x from hX, show f.mapMatrix Y = P.y from hY,
      P.word_eq, Matrix.one_apply, Pi.single_apply]
  obtain ⟨u, hu⟩ := isUnit_of_squareZero_mapMatrix_eq_one f hSq U hU
  have hu₁ : f.mapMatrix (↑u : Matrix ι ι A) = 1 := by rw [hu, hU]
  have hu₂ : f.mapMatrix (↑u⁻¹ : Matrix ι ι A) = 1 := by
    have h := congrArg f.mapMatrix u.inv_mul
    rw [map_mul, hu₁, mul_one, map_one] at h
    exact h
  let c := NestedCommutator.frameConjugation u
  let Q : MatrixPoint A exponents :=
    { x := c X
      y := c Y
      vector := (↑u⁻¹ : Matrix ι ι A) *ᵥ z
      commute := hXY.map c
      word_eq := by
        intro j
        rw [← map_pow, ← map_pow, ← map_mul]
        change ((↑u⁻¹ : Matrix ι ι A) * W j * (↑u : Matrix ι ι A)) *ᵥ ((↑u⁻¹ : Matrix ι ι A) *ᵥ z) =
          Pi.single j 1
        rw [Matrix.mulVec_mulVec, mul_assoc ((↑u⁻¹ : Matrix ι ι A) * W j),
          Units.mul_inv, mul_one, ← Matrix.mulVec_mulVec]
        have hcol : W j *ᵥ z = (↑u : Matrix ι ι A) *ᵥ Pi.single j 1 := by
          rw [Matrix.mulVec_single_one, hu]
          rfl
        rw [hcol, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] }
  refine ⟨Q, MatrixPoint.ext_data ?_ ?_ ?_⟩
  · change f.mapMatrix ((↑u⁻¹ : Matrix ι ι A) * X * (↑u : Matrix ι ι A)) = P.x
    simp only [map_mul, hu₁, hu₂, one_mul, mul_one]
    exact hX
  · change f.mapMatrix ((↑u⁻¹ : Matrix ι ι A) * Y * (↑u : Matrix ι ι A)) = P.y
    simp only [map_mul, hu₁, hu₂, one_mul, mul_one]
    exact hY
  · funext i
    change f (((↑u⁻¹ : Matrix ι ι A) *ᵥ z) i) = _
    rw [f.map_mulVec]
    change (f.mapMatrix (↑u⁻¹ : Matrix ι ι A) *ᵥ (f ∘ z)) i = _
    rw [hu₂, Matrix.one_mulVec, hz']

variable {S : Type*} [CommRing S] [Algebra S A] [Algebra S B]

/-- An algebra-valued chart point lifts once its two commuting multiplication
matrices lift to a commuting pair. -/
theorem exists_algHom_lift_of_commuting_lifts {exponents : ι → ℕ × ℕ}
    (f : A →ₐ[S] B) (hSurj : Function.Surjective f)
    (hSq : ∀ a b : A, f a = 0 → f b = 0 → a * b = 0)
    (g : CoordinateRing S exponents →ₐ[S] B) (X Y : Matrix ι ι A)
    (hX : X.map f = (pointOfHom g).x) (hY : Y.map f = (pointOfHom g).y)
    (hXY : Commute X Y) :
    ∃ q : CoordinateRing S exponents →ₐ[S] A, f.comp q = g := by
  obtain ⟨Q, hQ⟩ := (pointOfHom g).exists_lift_of_commuting_lifts f.toRingHom hSurj hSq
    X Y hX hY hXY
  refine ⟨homOfPoint Q, (homEquivMatrixPoint (S := S)).injective ?_⟩
  change pointOfHom (f.comp (homOfPoint Q)) = pointOfHom g
  rw [pointOfHom_comp, pointOfHom_homOfPoint, hQ]

end QtSelection.Geometry.MonomialChart.Representable
