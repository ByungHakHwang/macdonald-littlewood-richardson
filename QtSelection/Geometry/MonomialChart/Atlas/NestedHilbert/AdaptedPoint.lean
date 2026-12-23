import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedFrame
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicTests

/-!
# The normalized adapted description of a pair of nested chart points
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart MonomialChart.Representable

variable {R T ι : Type*} [CommRing R] [CommRing T] [Fintype ι] [DecidableEq ι]
variable {e : Option ι → ℕ × ℕ}

local notation "Mat" => Matrix (Option ι) (Option ι) R
local notation "Par" => linePreserving (R := R) (ι := ι)

/-- A commuting pair in its adapted monomial frame. The ordinary columns
are normalized, as is the coefficient on the line of the last column. -/
structure AdaptedNestedPoint (R : Type*) [CommRing R] (e : Option ι → ℕ × ℕ) where
  x : linePreserving (R := R) (ι := ι)
  y : linePreserving (R := R) (ι := ι)
  vector : Option ι → R
  commute : Commute x.val y.val
  someWord : ∀ i : ι, (word x y (e (some i))).val *ᵥ vector = Pi.single (some i) 1
  lastWord : ((word x y (e none)).val *ᵥ vector) none = 1

namespace AdaptedNestedPoint

theorem ext_data {P Q : AdaptedNestedPoint R e} (hx : P.x = Q.x) (hy : P.y = Q.y)
    (hv : P.vector = Q.vector) : P = Q := by
  cases P
  cases Q
  cases hx
  cases hy
  cases hv
  rfl

variable (P : AdaptedNestedPoint R e)

/-- Coefficient change preserves the normalization equations in the adapted frame. -/
def map (f : R →+* T) : AdaptedNestedPoint T e where
  x := linePreservingMap f P.x
  y := linePreservingMap f P.y
  vector := f ∘ P.vector
  commute := P.commute.map f.mapMatrix
  someWord i := by
    rw [word_mulVec_map, P.someWord i]
    funext j
    by_cases h : j = some i <;> simp [Function.comp_apply, h]
  lastWord := by rw [word_mulVec_map, Function.comp_apply, P.lastWord, map_one]

/-- The omitted monomial's coefficients in the smaller algebra. -/
def lastCoordinate : ι → R :=
  quotientVector ((word P.x P.y (e none)).val *ᵥ P.vector)

theorem lastCoordinate_map (f : R →+* T) :
    (P.map f).lastCoordinate = f ∘ P.lastCoordinate := by
  funext i
  change ((word (linePreservingMap f P.x) (linePreservingMap f P.y) (e none)).val *ᵥ
    (f ∘ P.vector)) (some i) = _
  rw [word_mulVec_map]
  rfl

/-- Recover the ordinary normalized point on the smaller chart. -/
def smallerPoint : MatrixPoint R (e ∘ some) where
  x := quotientMatrix P.x
  y := quotientMatrix P.y
  vector := quotientVector P.vector
  commute := (show Commute P.x P.y from Subtype.ext P.commute).map quotientMatrix
  word_eq i := by
    change (quotientMatrix P.x ^ (e (some i)).1 * quotientMatrix P.y ^ (e (some i)).2) *ᵥ
      quotientVector P.vector = _
    rw [← map_pow, ← map_pow, ← map_mul, quotientMatrix_mulVec]
    change quotientVector ((word P.x P.y (e (some i))).val *ᵥ P.vector) = _
    rw [P.someWord]
    funext j
    simp [Pi.single_apply, Option.some.injEq]

private theorem frame_eq_inv_shear :
    (↑(shearFrame P.lastCoordinate)⁻¹ : Mat) = wordFrame e P.x.val P.y.val P.vector := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have hw : wordFrame e P.x.val P.y.val P.vector *ᵥ Pi.single j 1 =
      (word P.x P.y (e j)).val *ᵥ P.vector := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hw, shearFrame_inv_mulVec]
  cases j with
  | some i =>
    rw [P.someWord i]
    simp
  | none =>
    funext j
    cases j with
    | none =>
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, padTop,
        Option.elim, mul_zero, add_zero]
      exact P.lastWord.symm
    | some i =>
      change ((Pi.single none 1 : Option ι → R) (some i)) +
        ((Pi.single none 1 : Option ι → R) none) * P.lastCoordinate i = _
      simp [lastCoordinate]

/-- Recover the ordinary normalized point on the larger chart. -/
def largerPoint : MatrixPoint R e :=
  normalizePoint e P.x.val P.y.val P.vector P.commute (shearFrame P.lastCoordinate)⁻¹
    P.frame_eq_inv_shear

def canonicalProjection : (Option ι → R) →ₗ[R] (ι → R) :=
  quotientVector.comp ((↑(shearFrame P.lastCoordinate)⁻¹ : Mat).mulVecLin)

theorem canonicalProjection_vector :
    P.canonicalProjection P.largerPoint.vector = P.smallerPoint.vector := by
  let U := shearFrame P.lastCoordinate
  change quotientVector ((↑U⁻¹ : Mat) *ᵥ ((U : Mat) *ᵥ P.vector)) = quotientVector P.vector
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem canonicalProjection_operators (a : QuadraticChart.PlaneVar) (z : Option ι → R) :
    P.canonicalProjection (P.largerPoint.toOperators.operator a z) =
      P.smallerPoint.toOperators.operator a (P.canonicalProjection z) := by
  let U := shearFrame P.lastCoordinate
  have h (X : Par) :
      quotientVector ((↑U⁻¹ : Mat) *ᵥ (frameConjugation U⁻¹ X.val *ᵥ z)) =
        quotientMatrix X *ᵥ quotientVector ((↑U⁻¹ : Mat) *ᵥ z) := by
    rw [frameConjugation_mulVec, inv_inv, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
      quotientMatrix_mulVec]
  cases a
  · exact h P.x
  · exact h P.y

theorem ideal_contained : P.largerPoint.toOperators.ideal ≤ P.smallerPoint.toOperators.ideal :=
  ideal_le_of_intertwining P.largerPoint P.smallerPoint P.canonicalProjection
    P.canonicalProjection_vector P.canonicalProjection_operators

theorem coordinateProjection_last :
    coordinateProjection P.largerPoint P.smallerPoint P.ideal_contained (Pi.single none 1) =
      P.lastCoordinate := by
  rw [coordinateProjection_eq_of_intertwining _ _ _ P.canonicalProjection_vector
    P.canonicalProjection_operators]
  change quotientVector ((↑(shearFrame P.lastCoordinate)⁻¹ : Mat) *ᵥ Pi.single none 1) = _
  rw [shearFrame_inv_mulVec, map_add, map_smul]
  funext i
  simp [padTop]

theorem map_smallerPoint (f : R →+* T) :
    (P.map f).smallerPoint = P.smallerPoint.map f := by
  apply MatrixPoint.ext_data <;> rfl

theorem map_largerPoint (f : R →+* T) :
    (P.map f).largerPoint = P.largerPoint.map f := by
  have hU := shearFrame_map f P.lastCoordinate
  apply MatrixPoint.ext_data
  · change frameConjugation (shearFrame (P.map f).lastCoordinate)⁻¹ (P.x.val.map f) =
      (frameConjugation (shearFrame P.lastCoordinate)⁻¹ P.x.val).map f
    rw [frameConjugation_map, map_inv, hU, lastCoordinate_map]
  · change frameConjugation (shearFrame (P.map f).lastCoordinate)⁻¹ (P.y.val.map f) =
      (frameConjugation (shearFrame P.lastCoordinate)⁻¹ P.y.val).map f
    rw [frameConjugation_map, map_inv, hU, lastCoordinate_map]
  · funext i
    change ((↑(shearFrame (P.map f).lastCoordinate) : Matrix (Option ι) (Option ι) T) *ᵥ
      (f ∘ P.vector)) i = f (((↑(shearFrame P.lastCoordinate) : Mat) *ᵥ P.vector) i)
    rw [f.map_mulVec, lastCoordinate_map, ← hU]
    rfl

end AdaptedNestedPoint

/-- The two monomial chart points with inclusion of their ideals. -/
abbrev ContainedMatrixPoints (R : Type*) [CommRing R] (e : Option ι → ℕ × ℕ) :=
  {p : MatrixPoint R e × MatrixPoint R (e ∘ some) //
    p.1.toOperators.ideal ≤ p.2.toOperators.ideal}

/-- The adapted normalized equations represent the same nested families as
the pair of original monomial charts. -/
def adaptedNestedPointEquiv : AdaptedNestedPoint R e ≃ ContainedMatrixPoints R e := by
  let g := fun (P : AdaptedNestedPoint R e) ↦
    (⟨(P.largerPoint, P.smallerPoint), P.ideal_contained⟩ : ContainedMatrixPoints R e)
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro P Q h
    have hbig : P.largerPoint = Q.largerPoint := congrArg (fun p ↦ p.val.1) h
    have ha : P.lastCoordinate = Q.lastCoordinate := by
      have eq := congrArg (fun t : ContainedMatrixPoints R e ↦
        coordinateProjection t.val.1 t.val.2 t.property (Pi.single none 1)) h
      exact P.coordinateProjection_last.symm.trans (eq.trans Q.coordinateProjection_last)
    let U := shearFrame P.lastCoordinate
    have hx : frameConjugation U⁻¹ P.x.val = frameConjugation U⁻¹ Q.x.val := by
      have eq := congrArg MatrixPoint.x hbig
      change frameConjugation U⁻¹ P.x.val =
        frameConjugation (shearFrame Q.lastCoordinate)⁻¹ Q.x.val at eq
      rw [← ha] at eq
      exact eq
    have hy : frameConjugation U⁻¹ P.y.val = frameConjugation U⁻¹ Q.y.val := by
      have eq := congrArg MatrixPoint.y hbig
      change frameConjugation U⁻¹ P.y.val =
        frameConjugation (shearFrame Q.lastCoordinate)⁻¹ Q.y.val at eq
      rw [← ha] at eq
      exact eq
    have hv : (↑U : Mat) *ᵥ P.vector = (↑U : Mat) *ᵥ Q.vector := by
      have eq := congrArg MatrixPoint.vector hbig
      change (↑U : Mat) *ᵥ P.vector = (↑(shearFrame Q.lastCoordinate) : Mat) *ᵥ Q.vector at eq
      rw [← ha] at eq
      exact eq
    refine AdaptedNestedPoint.ext_data (Subtype.ext ?_) (Subtype.ext ?_) ?_
    · have eq := congrArg (frameConjugation U) hx
      simpa only [frameConjugation_inv_symm] using eq
    · have eq := congrArg (frameConjugation U) hy
      simpa only [frameConjugation_inv_symm] using eq
    · have eq := congrArg (fun v ↦ (↑U⁻¹ : Mat) *ᵥ v) hv
      simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using eq
  · intro t
    let P := t.val.1
    let Q := t.val.2
    obtain ⟨a, X, Y, v, hx, hy, hv, hc, hX, hY, hV, hs, hn⟩ :=
      exists_adapted_nested_frame P Q t.property
    let A : AdaptedNestedPoint R e := ⟨X, Y, v, hc, hs, hn⟩
    let U := shearFrame a
    have hWord : (word X Y (e none)).val *ᵥ v = (↑U⁻¹ : Mat) *ᵥ Pi.single none 1 := by
      rw [word_val, hx, hy, hv, frameConjugation_word_mulVec, P.word_eq]
    have ha : A.lastCoordinate = a := by
      change quotientVector ((word X Y (e none)).val *ᵥ v) = a
      rw [hWord, shearFrame_inv_mulVec, map_add, map_smul]
      funext i
      simp [padTop]
    refine ⟨A, Subtype.ext (Prod.ext ?_ (MatrixPoint.ext_data hX hY hV))⟩
    apply MatrixPoint.ext_data
    · change frameConjugation (shearFrame A.lastCoordinate)⁻¹ X.val = P.x
      rw [ha, hx, frameConjugation_inv_trans]
    · change frameConjugation (shearFrame A.lastCoordinate)⁻¹ Y.val = P.y
      rw [ha, hy, frameConjugation_inv_trans]
    · change (↑(shearFrame A.lastCoordinate) : Mat) *ᵥ v = P.vector
      rw [ha, hv, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

end QtSelection.Geometry.NestedCommutator
