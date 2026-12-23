import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedFrame

/-!
# Simultaneously lifting nested monomial chart points

Correcting a commuting pair while preserving a line lifts both chart points.
After changing each cyclic frame, the quotient by the line intertwines their
operators and gives containment of the corresponding plane ideals.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart MonomialChart.Representable
open QuadraticChart (PlaneVar)

section CompatibleNormalization

variable {R ι κ : Type*} [CommRing R]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (e : ι → ℕ × ℕ) (d : κ → ℕ × ℕ)
variable (X Y : Matrix ι ι R) (a : ι → R) (h : Commute X Y)
  (A B : Matrix κ κ R) (b : κ → R) (k : Commute A B)
variable (U : (Matrix ι ι R)ˣ) (hu : (U : Matrix ι ι R) = wordFrame e X Y a)
  (V : (Matrix κ κ R)ˣ) (hv : (V : Matrix κ κ R) = wordFrame d A B b)

private theorem normalize_ideal_le_of_intertwining
    (π : (ι → R) →ₗ[R] (κ → R)) (hVector : π a = b)
    (hx : ∀ w, π (X *ᵥ w) = A *ᵥ π w) (hy : ∀ w, π (Y *ᵥ w) = B *ᵥ π w) :
    (normalizePoint e X Y a h U hu).toOperators.ideal ≤
      (normalizePoint d A B b k V hv).toOperators.ideal := by
  let M := (U : Matrix ι ι R)
  let N := (V : Matrix κ κ R)
  let N' := (↑V⁻¹ : Matrix κ κ R)
  let ρ := N'.mulVecLin.comp (π.comp M.mulVecLin)
  apply ideal_le_of_intertwining _ _ ρ
  · change N' *ᵥ π (M *ᵥ ((↑U⁻¹ : Matrix ι ι R) *ᵥ a)) = N' *ᵥ b
    rw [Matrix.mulVec_mulVec, show M * (↑U⁻¹ : Matrix ι ι R) = 1 from U.mul_inv,
      Matrix.one_mulVec, hVector]
  · intro u w
    have hConj (D : Matrix ι ι R) (E : Matrix κ κ R)
        (g : ∀ v, π (D *ᵥ v) = E *ᵥ π v) :
        ρ (frameConjugation U D *ᵥ w) = frameConjugation V E *ᵥ ρ w := by
      change N' *ᵥ π (M *ᵥ (frameConjugation U D *ᵥ w)) =
        frameConjugation V E *ᵥ (N' *ᵥ π (M *ᵥ w))
      rw [frameConjugation_mulVec, frameConjugation_mulVec,
        Matrix.mulVec_mulVec _ M, show M * (↑U⁻¹ : Matrix ι ι R) = 1 from U.mul_inv,
        Matrix.one_mulVec, Matrix.mulVec_mulVec _ N, show N * N' = 1 from V.mul_inv,
        Matrix.one_mulVec, g]
    cases u with
    | x => exact hConj X A hx
    | y => exact hConj Y B hy

end CompatibleNormalization

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

local notation "MR" => Matrix (Option ι) (Option ι) R
local notation "PR" => linePreserving (R := R) (ι := ι)
local notation "PS" => linePreserving (R := S) (ι := ι)

private theorem quotientMatrix_map_apply (f : R →+* S) (X : PR) (Y : PS)
    (h : X.val.map f = Y.val) :
    (quotientMatrix X).map f = quotientMatrix Y := by
  ext i j
  exact congrArg (fun Z : Matrix (Option ι) (Option ι) S ↦ Z (some i) (some j)) h

/-- To lift a nested pair across a square-zero extension it suffices to lift
the line-preserving commuting pair in its adapted frame. -/
theorem exists_nestedMatrixPoint_lift_of_parabolic_lifts
    (f : R →+* S) (hf : Function.Surjective f)
    (hSq : ∀ a b : R, f a = 0 → f b = 0 → a * b = 0)
    {e : Option ι → ℕ × ℕ}
    (hLift : ∀ (X Y : PS) (v : Option ι → S),
      Commute X.val Y.val →
      (∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1) →
      ((word X Y (e none)).val *ᵥ v) none = 1 →
      ∃ X' Y' : PR, X'.val.map f = X.val ∧ Y'.val.map f = Y.val ∧ Commute X'.val Y'.val)
    (P : MatrixPoint S e) (Q : MatrixPoint S (e ∘ some))
    (h : P.toOperators.ideal ≤ Q.toOperators.ideal) :
    ∃ (P' : MatrixPoint R e) (Q' : MatrixPoint R (e ∘ some)),
      P'.map f = P ∧ Q'.map f = Q ∧ P'.toOperators.ideal ≤ Q'.toOperators.ideal := by
  obtain ⟨a, X, Y, v, hx, hy, hv, hCommute, hx', hy', hv', hw, hn⟩ :=
    exists_adapted_nested_frame P Q h
  obtain ⟨L, M, hL, hM, hLM⟩ := hLift X Y v hCommute hw hn
  choose a' ha' using fun i ↦ hf (a i)
  choose v' hv'Lift using fun i ↦ hf (v i)
  have ha : f ∘ a' = a := funext ha'
  have hvr : f ∘ v' = v := funext hv'Lift
  let U := shearFrame a'
  let Ab : MR := frameConjugation U⁻¹ L.val
  let Bb : MR := frameConjugation U⁻¹ M.val
  let vb := (U : MR) *ᵥ v'
  let As := quotientMatrix L
  let Bs := quotientMatrix M
  let vs := quotientVector v'
  have hbA : Ab.map f = P.x := by
    dsimp only [Ab]
    rw [frameConjugation_map, map_inv, show Units.map f.mapMatrix.toMonoidHom U = shearFrame a from by
          rw [shearFrame_map, ha], hL, hx, frameConjugation_inv_trans]
  have hbB : Bb.map f = P.y := by
    dsimp only [Bb]
    rw [frameConjugation_map, map_inv, show Units.map f.mapMatrix.toMonoidHom U = shearFrame a from by
          rw [shearFrame_map, ha], hM, hy, frameConjugation_inv_trans]
  have hbV : f ∘ vb = P.vector := by
    funext i
    change f (((U : MR) *ᵥ v') i) = _
    rw [f.map_mulVec, hvr]
    change ((↑(Units.map f.mapMatrix.toMonoidHom U) : Matrix (Option ι) (Option ι) S) *ᵥ v) i = _
    rw [show Units.map f.mapMatrix.toMonoidHom U = shearFrame a from by rw [shearFrame_map, ha],
      hv, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hsA : As.map f = Q.x := (quotientMatrix_map_apply f L X hL).trans hx'
  have hsB : Bs.map f = Q.y := (quotientMatrix_map_apply f M Y hM).trans hy'
  have hsV : f ∘ vs = Q.vector := by
    change quotientVector (f ∘ v') = Q.vector
    rw [hvr, hv']
  have hcBig : Commute Ab Bb := hLM.map (frameConjugation U⁻¹)
  have hcSmall : Commute As Bs := by
    have hP : Commute L M := Subtype.ext hLM
    exact hP.map quotientMatrix
  have hUnitBig := isUnit_of_squareZero_mapMatrix_eq_one f hSq (wordFrame e Ab Bb vb) (by
    change (wordFrame e Ab Bb vb).map f = 1
    rw [wordFrame_map, hbA, hbB, hbV, wordFrame_point])
  have hUnitSmall := isUnit_of_squareZero_mapMatrix_eq_one f hSq (wordFrame (e ∘ some) As Bs vs) (by
    change (wordFrame (e ∘ some) As Bs vs).map f = 1
    rw [wordFrame_map, hsA, hsB, hsV, wordFrame_point])
  obtain ⟨Ub, hUb⟩ := hUnitBig
  obtain ⟨Us, hUs⟩ := hUnitSmall
  let P' := normalizePoint e Ab Bb vb hcBig Ub hUb
  let Q' := normalizePoint (e ∘ some) As Bs vs hcSmall Us hUs
  refine ⟨P', Q', normalizePoint_map_eq f P Ab Bb vb hcBig Ub hUb hbA hbB hbV,
    normalizePoint_map_eq f Q As Bs vs hcSmall Us hUs hsA hsB hsV, ?_⟩
  let π := quotientVector.comp ((↑U⁻¹ : MR).mulVecLin)
  apply normalize_ideal_le_of_intertwining _ _ _ _ _ _ _ _ _ _ _ _ _ _ π
  · change quotientVector ((↑U⁻¹ : MR) *ᵥ ((U : MR) *ᵥ v')) = vs
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  · intro w
    change quotientVector ((↑U⁻¹ : MR) *ᵥ (frameConjugation U⁻¹ L.val *ᵥ w)) =
      quotientMatrix L *ᵥ quotientVector ((↑U⁻¹ : MR) *ᵥ w)
    rw [frameConjugation_mulVec, inv_inv, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
      quotientMatrix_mulVec]
  · intro w
    change quotientVector ((↑U⁻¹ : MR) *ᵥ (frameConjugation U⁻¹ M.val *ᵥ w)) =
      quotientMatrix M *ᵥ quotientVector ((↑U⁻¹ : MR) *ᵥ w)
    rw [frameConjugation_mulVec, inv_inv, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
      quotientMatrix_mulVec]

end QtSelection.Geometry.NestedCommutator
