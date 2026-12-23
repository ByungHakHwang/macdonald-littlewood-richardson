import QtSelection.LR.Horn.Spectra.SchubertFramePolynomial

/-!
# Exact polynomial fibres of a Schubert position stratum

For invertible frames, a polynomial parameter tuple determines a plane
and the exact cell of each image. The normalized coordinates of those
planes recover the tuple, including each rectangular frame block.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Plane (n : ℕ) := Submodule ℂ (Fin n → ℂ)

variable {n : ℕ} {ρ : Type*}

private theorem map_coordinate_frame_block_le (S T : Finset (Fin n)) (z : SchubertFrameEntry S T → ℂ) :
    (flagCoordinateSubspace S).map (schubertFrameBlockMatrix S T z).mulVecLin ≤ flagCoordinateSubspace T := by
  rintro _ ⟨v, hv, rfl⟩
  apply (mem_flagCoordinateSubspace _ _).mpr
  intro i hi
  change ((schubertFrameBlockMatrix S T z) *ᵥ v) i = 0
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ S
  · have hBlock : schubertFrameBlockMatrix S T z i j = 0 := by simp [schubertFrameBlockMatrix, hi, hj]
    rw [hBlock, zero_mul]
  · rw [(mem_flagCoordinateSubspace _ _).mp hv j hj, mul_zero]

private theorem finrank_of_coordinateSchubertCell (S : Finset (Fin n)) (W : CoordinateSchubertCell S) :
    Module.finrank ℂ W.val = S.card := by
  exact (card_flagPosition W.val (coordinateHead n) (Module.finrank_fin_fun ℂ)
    (monotone_coordinateHead n) finrank_coordinateHead).symm.trans (congrArg Finset.card W.property)

private theorem schubertFrameBlockMatrix_injective (S T : Finset (Fin n)) :
    Function.Injective (schubertFrameBlockMatrix S T) := by
  intro z w hw
  funext a
  obtain ⟨⟨i, j⟩, hp⟩ := a
  have h := congrArg (fun F : Square n ↦ F i j) hw
  simpa only [schubertFrameBlockMatrix, Matrix.of_apply, dite_eq_left hp] using h

/-- At invertible frames and equal position cardinalities, the polynomial
fibre parametrizes exactly the planes with the specified positions. -/
def schubertFramePositionFiberEquiv (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (hCard : ∀ j, (T j).card = S.card) (y : ρ × Fin n × Fin n → ℂ)
    (hDet : ∀ j, (Matrix.of fun i k : Fin n ↦ y (j, i, k)).det ≠ 0) :
    {x : SchubertFrameVariable S T → ℂ //
      (fun u ↦ MvPolynomial.eval x (schubertFrameParameterPolynomial S T u)) = y} ≃
    {W : Plane n // flagPosition W (coordinateHead n) = S ∧ ∀ j,
      flagPosition (W.map (Matrix.of fun i k ↦ y (j, i, k)).mulVecLin) (coordinateHead n) = T j} := by
  let F (j : ρ) : Square n := Matrix.of fun i k ↦ y (j, i, k)
  let X := {x : SchubertFrameVariable S T → ℂ //
    (fun u ↦ MvPolynomial.eval x (schubertFrameParameterPolynomial S T u)) = y}
  let a (x : X) (i : SchubertFreeEntry S) := x.val (.inl i)
  let b (x : X) (j : ρ) (i : SchubertFreeEntry (T j)) := x.val (.inr ⟨j, .inl i⟩)
  let z (x : X) (j : ρ) (i : SchubertFrameEntry S (T j)) := x.val (.inr ⟨j, .inr i⟩)
  let W (x : X) : CoordinateSchubertCell S := coordinateSchubertCellEquiv S (a x)
  let Z (x : X) (j : ρ) : CoordinateSchubertCell (T j) := coordinateSchubertCellEquiv (T j) (b x j)
  have hFac (x : X) (j : ρ) : F j = schubertCellShear (T j) (b x j) *
      schubertFrameBlockMatrix S (T j) (z x j) * (1 - schubertCellShearPart S (a x)) := by
    have hEq : Matrix.of (fun i k ↦ MvPolynomial.eval x.val (schubertFrameParameterPolynomial S T (j, i, k))) =
        F j := Matrix.ext (fun i k ↦ congrFun x.property (j, i, k))
    exact hEq.symm.trans (eval_parameterPolynomial S T x.val j)
  have hWMap (x : X) (j : ρ) : (W x).val.map (F j).mulVecLin = (Z x j).val := by
    have hEq : (W x).val.map (F j).mulVecLin =
        ((flagCoordinateSubspace S).map (schubertFrameBlockMatrix S (T j) (z x j)).mulVecLin).map
          (schubertCellShear (T j) (b x j)).mulVecLin := by
      calc
        _ = (flagCoordinateSubspace S).map (F j * schubertCellShear S (a x)).mulVecLin := by
          rw [Matrix.mulVecLin_mul, Submodule.map_comp, map_flagCoordinateSubspace_schubertCellShear]
          rfl
        _ = (flagCoordinateSubspace S).map
            (schubertCellShear (T j) (b x j) * schubertFrameBlockMatrix S (T j) (z x j)).mulVecLin := by
          rw [hFac x j, Matrix.mul_assoc, sub_mul_schubertCellShear, Matrix.mul_one]
        _ = _ := by rw [Matrix.mulVecLin_mul, Submodule.map_comp]
    have hLe : (W x).val.map (F j).mulVecLin ≤ (Z x j).val := by
      rw [hEq]
      change _ ≤ (schubertCellMatrix (T j) (b x j)).mulVecLin.range
      rw [← map_flagCoordinateSubspace_schubertCellShear]
      exact Submodule.map_mono (map_coordinate_frame_block_le S (T j) (z x j))
    apply Submodule.eq_of_le_of_finrank_le hLe
    have hImage : Module.finrank ℂ ((W x).val.map (F j).mulVecLin) = S.card :=
      ((Submodule.equivMapOfInjective _ (Matrix.mulVec_injective_of_det_ne_zero (hDet j)) (W x).val).finrank_eq).symm.trans
        (finrank_of_coordinateSchubertCell S (W x))
    rw [hImage, finrank_of_coordinateSchubertCell _ (Z x j), hCard]
  have hBlock (x : X) (j : ρ) : (1 - schubertCellShearPart (T j) (b x j)) * F j * schubertCellShear S (a x) =
      schubertFrameBlockMatrix S (T j) (z x j) := by
    rw [hFac x j]
    calc
      _ = ((1 - schubertCellShearPart (T j) (b x j)) * schubertCellShear (T j) (b x j)) *
          schubertFrameBlockMatrix S (T j) (z x j) *
            ((1 - schubertCellShearPart S (a x)) * schubertCellShear S (a x)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [sub_mul_schubertCellShear, sub_mul_schubertCellShear, Matrix.one_mul, Matrix.mul_one]
  let Y := {V : Plane n // flagPosition V (coordinateHead n) = S ∧ ∀ j,
      flagPosition (V.map (F j).mulVecLin) (coordinateHead n) = T j}
  let pas (x : X) : Y :=
    ⟨(W x).val, (W x).property, fun j ↦ hWMap x j ▸ (Z x j).property⟩
  have hInj : Function.Injective pas := by
    intro x x' hx
    have hW : (W x).val = (W x').val := congrArg (fun V : Y ↦ (V : Plane n)) hx
    have ha : a x = a x' := (coordinateSchubertCellEquiv S).injective (Subtype.ext hW)
    have hb (j : ρ) : b x j = b x' j := by
      apply (coordinateSchubertCellEquiv (T j)).injective
      apply Subtype.ext
      exact (hWMap x j).symm.trans ((congrArg (fun V : Plane n ↦ V.map (F j).mulVecLin) hW).trans (hWMap x' j))
    have hz (j : ρ) : z x j = z x' j := by
      apply schubertFrameBlockMatrix_injective S (T j)
      rw [← hBlock x j, ← hBlock x' j, ha, hb j]
    apply Subtype.ext
    funext u
    rcases u with i | ⟨j, i | i⟩
    · exact congrFun ha i
    · exact congrFun (hb j) i
    · exact congrFun (hz j) i
  have hSurj : Function.Surjective pas := by
    intro V
    obtain ⟨x, hx, hp⟩ := exists_schubertFramePolynomial_parameter S T F V.val V.property.1 V.property.2
    exact ⟨⟨x, funext hp⟩, Subtype.ext hx⟩
  exact Equiv.ofBijective pas ⟨hInj, hSurj⟩

end QtSelection.LR.Horn
