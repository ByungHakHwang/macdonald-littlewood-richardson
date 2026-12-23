import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CyclicFrame
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicCommutator

/-!
# An adapted frame for a nested pair of monomial charts

The first coordinates retain their monomial vectors. The last monomial is
adjusted by subtracting its image in the smaller coordinate algebra.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart MonomialChart.Representable
open QuadraticChart (PlaneVar)

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (Option ι) (Option ι) R
local notation "Par" => linePreserving (R := R) (ι := ι)

def padTop (a : ι → R) : Option ι → R :=
  fun i ↦ i.elim 0 a

private def shearPart (a : ι → R) : Mat :=
  vecMulVec (padTop a) (Pi.single none 1)

private theorem shearPart_sq (a : ι → R) : shearPart a * shearPart a = 0 := by
  unfold shearPart
  rw [Matrix.vecMulVec_mul_vecMulVec, single_dotProduct, padTop]
  simp

/-- Subtract the smaller coordinates of the last basis vector. -/
def shearFrame (a : ι → R) : Matˣ where
  val := 1 - shearPart a
  inv := 1 + shearPart a
  val_inv := by
    calc
      _ = 1 - shearPart a * shearPart a := by noncomm_ring
      _ = 1 := by rw [shearPart_sq, sub_zero]
  inv_val := by
    calc
      _ = 1 - shearPart a * shearPart a := by noncomm_ring
      _ = 1 := by rw [shearPart_sq, sub_zero]

private theorem shearPart_mulVec (a : ι → R) (v : Option ι → R) :
    shearPart a *ᵥ v = v none • padTop a := by
  rw [shearPart, Matrix.vecMulVec_mulVec, single_dotProduct, one_mul]
  funext i
  change padTop a i * v none = v none * padTop a i
  exact mul_comm _ _

theorem shearFrame_mulVec (a : ι → R) (v : Option ι → R) :
    (↑(shearFrame a) : Mat) *ᵥ v = v - v none • padTop a := by
  change (1 - shearPart a) *ᵥ v = _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, shearPart_mulVec]

theorem shearFrame_inv_mulVec (a : ι → R) (v : Option ι → R) :
    (↑(shearFrame a)⁻¹ : Mat) *ᵥ v = v + v none • padTop a := by
  change (1 + shearPart a) *ᵥ v = _
  rw [Matrix.add_mulVec, Matrix.one_mulVec, shearPart_mulVec]

theorem shearFrame_map (f : R →+* S) (a : ι → R) :
    Units.map f.mapMatrix.toMonoidHom (shearFrame a) = shearFrame (f ∘ a) := by
  apply Units.ext
  change f.mapMatrix (1 - shearPart a) = 1 - shearPart (f ∘ a)
  rw [map_sub, map_one]
  congr 1
  ext i j
  change f (padTop a i * (Pi.single none 1 : Option ι → R) j) =
    padTop (f ∘ a) i * (Pi.single none 1 : Option ι → S) j
  rw [map_mul]
  cases i <;> cases j <;> simp [padTop]

variable {e : Option ι → ℕ × ℕ} (P : MatrixPoint R e)
  (Q : MatrixPoint R (e ∘ some)) (h : P.toOperators.ideal ≤ Q.toOperators.ideal)

local notation "π" => coordinateProjection P Q h

theorem coordinateProjection_single_some (i : ι) :
    π (Pi.single (some i) 1) = Pi.single i 1 := by
  have eq := coordinateProjection_orbit P Q h
    (MonomialChart.word (R := R) (e (some i)))
  change π (P.toOperators.orbit (MonomialChart.word (R := R) (e (some i)))) =
    Q.toOperators.orbit (MonomialChart.word (R := R) ((e ∘ some) i)) at eq
  rw [Operators.orbit_word, Operators.orbit_word, Pi.basisFun_apply, Pi.basisFun_apply] at eq
  exact eq

private theorem coordinateProjection_apply (v : Option ι → R) :
    π v = quotientVector v + v none • π (Pi.single none 1) := by
  let a := π (Pi.single none 1)
  let l : (Option ι → R) →ₗ[R] (ι → R) :=
    quotientVector + (LinearMap.proj none).smulRight a
  have he : π = l := by
    apply (Pi.basisFun R (Option ι)).ext
    intro j
    rw [Pi.basisFun_apply]
    cases j with
    | none =>
      change a = quotientVector (Pi.single none 1) + (Pi.single none 1 : Option ι → R) none • a
      rw [Pi.single_eq_same, one_smul]
      have hz : quotientVector (Pi.single none 1 : Option ι → R) = 0 := by
        funext i
        simp [quotientVector_apply]
      rw [hz, zero_add]
    | some i =>
      rw [coordinateProjection_single_some P Q h]
      change (Pi.single i 1 : ι → R) = quotientVector (Pi.single (some i) 1) +
        (Pi.single (some i) 1 : Option ι → R) none • a
      have hv : quotientVector (Pi.single (some i) 1 : Option ι → R) = Pi.single i 1 := by
        funext j
        simp [Pi.single_apply, Option.some.injEq]
      rw [hv]
      simp
  exact DFunLike.congr_fun he v

private theorem coordinateProjection_shear (v : Option ι → R) :
    π ((↑(shearFrame (π (Pi.single none 1))) : Mat) *ᵥ v) = quotientVector v := by
  let a := π (Pi.single none 1)
  rw [shearFrame_mulVec, coordinateProjection_apply P Q h]
  change quotientVector (v - v none • padTop a) +
    (v - v none • padTop a) none • a = quotientVector v
  rw [map_sub, map_smul]
  have hq : quotientVector (padTop a) = a := rfl
  rw [hq]
  change quotientVector v - v none • a + (v none - v none * 0) • a = quotientVector v
  rw [mul_zero, sub_zero, sub_add_cancel]

private theorem frame_intertwine (M : Mat) (N : Matrix ι ι R)
    (he : ∀ v, π (M *ᵥ v) = N *ᵥ π v) :
    ∀ v, quotientVector (frameConjugation (shearFrame (π (Pi.single none 1))) M *ᵥ v) =
      N *ᵥ quotientVector v := by
  intro v
  let U := shearFrame (π (Pi.single none 1))
  calc
    _ = π ((↑U : Mat) *ᵥ (frameConjugation U M *ᵥ v)) :=
      (coordinateProjection_shear P Q h _).symm
    _ = π (M *ᵥ ((↑U : Mat) *ᵥ v)) := by
      rw [frameConjugation_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    _ = _ := by rw [he, coordinateProjection_shear P Q h]

private theorem frame_preserves_line (M : Mat) (N : Matrix ι ι R)
    (he : ∀ v, π (M *ᵥ v) = N *ᵥ π v) :
    frameConjugation (shearFrame (π (Pi.single none 1))) M ∈ Par := by
  apply (mem_linePreserving_iff _).mpr
  intro i
  have hv : quotientVector (Pi.single none 1 : Option ι → R) = 0 := by
    funext j
    simp [quotientVector_apply]
  have hc := congrFun (frame_intertwine P Q h M N he (Pi.single none 1)) i
  rw [hv, Matrix.mulVec_zero, Matrix.mulVec_single_one, quotientVector_apply] at hc
  exact hc

include h in
/-- The simultaneous adapted frame of the two actual chart points. -/
theorem exists_adapted_nested_frame_with_parameter :
    ∃ (a : ι → R) (X Y : Par) (v : Option ι → R),
      X.val = frameConjugation (shearFrame a) P.x ∧
      Y.val = frameConjugation (shearFrame a) P.y ∧
      v = (↑(shearFrame a)⁻¹ : Mat) *ᵥ P.vector ∧
      Commute X.val Y.val ∧
      quotientMatrix X = Q.x ∧ quotientMatrix Y = Q.y ∧ quotientVector v = Q.vector ∧
      (∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1) ∧
      ((word X Y (e none)).val *ᵥ v) none = 1 ∧
      a = coordinateProjection P Q h (Pi.single none 1) := by
  let a := π (Pi.single none 1)
  let U := shearFrame a
  have hx (v : Option ι → R) : π (P.x *ᵥ v) = Q.x *ᵥ π v := by
    exact coordinateProjection_operator P Q h .x v
  have hy (v : Option ι → R) : π (P.y *ᵥ v) = Q.y *ᵥ π v := by
    exact coordinateProjection_operator P Q h .y v
  let X : Par := ⟨frameConjugation U P.x, frame_preserves_line P Q h P.x Q.x hx⟩
  let Y : Par := ⟨frameConjugation U P.y, frame_preserves_line P Q h P.y Q.y hy⟩
  let v := (↑U⁻¹ : Mat) *ᵥ P.vector
  have hTop (M : Mat) (N : Matrix ι ι R) (hM : ∀ v, π (M *ᵥ v) = N *ᵥ π v) :
      quotientMatrix (⟨frameConjugation U M, frame_preserves_line P Q h M N hM⟩ : Par) = N := by
    ext i j
    have eq := congrFun (frame_intertwine P Q h M N hM (Pi.single (some j) 1)) i
    have hv : quotientVector (Pi.single (some j) 1 : Option ι → R) = Pi.single j 1 := by
      funext k
      simp [Pi.single_apply, Option.some.injEq]
    rw [hv, Matrix.mulVec_single_one, Matrix.mulVec_single_one, quotientVector_apply] at eq
    exact eq
  have hv : quotientVector v = Q.vector := by
    rw [← coordinateProjection_shear P Q h v]
    change π ((↑U : Mat) *ᵥ ((↑U⁻¹ : Mat) *ᵥ P.vector)) = _
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, coordinateProjection_vector]
  have hw (j : Option ι) : (word X Y (e j)).val *ᵥ v = (↑U⁻¹ : Mat) *ᵥ Pi.single j 1 := by
    rw [word_val]
    change ((frameConjugation U P.x) ^ (e j).1 * (frameConjugation U P.y) ^ (e j).2) *ᵥ v = _
    rw [← map_pow, ← map_pow, ← map_mul, frameConjugation_mulVec]
    dsimp only [v]
    rw [Matrix.mulVec_mulVec P.vector (↑U : Mat) (↑U⁻¹ : Mat), Units.mul_inv, Matrix.one_mulVec,
      P.word_eq]
  refine ⟨a, X, Y, v, rfl, rfl, rfl, P.commute.map (frameConjugation U),
    hTop P.x Q.x hx, hTop P.y Q.y hy, hv, ?_, ?_, rfl⟩
  · intro i
    rw [hw (some i), shearFrame_inv_mulVec]
    simp
  · rw [hw none, shearFrame_inv_mulVec]
    simp [padTop]

include h in
/-- The simultaneous adapted frame of the two actual chart points. -/
theorem exists_adapted_nested_frame :
    ∃ (a : ι → R) (X Y : Par) (v : Option ι → R),
      X.val = frameConjugation (shearFrame a) P.x ∧
      Y.val = frameConjugation (shearFrame a) P.y ∧
      v = (↑(shearFrame a)⁻¹ : Mat) *ᵥ P.vector ∧
      Commute X.val Y.val ∧
      quotientMatrix X = Q.x ∧ quotientMatrix Y = Q.y ∧ quotientVector v = Q.vector ∧
      (∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1) ∧
      ((word X Y (e none)).val *ᵥ v) none = 1 := by
  obtain ⟨a, X, Y, v, hx, hy, hv, hXY, hX, hY, hV, hs, hn, _⟩ :=
    exists_adapted_nested_frame_with_parameter P Q h
  exact ⟨a, X, Y, v, hx, hy, hv, hXY, hX, hY, hV, hs, hn⟩

end QtSelection.Geometry.NestedCommutator
