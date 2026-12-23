import QtSelection.LR.Horn.Spectra.SchubertCellShear

/-!
# Parameters for maps between normalized Schubert cells

After polynomial changes of coordinates, a map sending one Schubert
plane into another has the corresponding rectangular block zero.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

/-- Matrix entries outside the block from selected columns to omitted rows. -/
def SchubertFrameEntry (S T : Finset (Fin n)) : Type :=
  {p : Fin n × Fin n // ¬ (p.1 ∉ T ∧ p.2 ∈ S)}

instance (S T : Finset (Fin n)) : Fintype (SchubertFrameEntry S T) := by
  unfold SchubertFrameEntry
  infer_instance

/-- A matrix with the rectangular block carrying `S` outside `T` omitted. -/
def schubertFrameBlockMatrix (S T : Finset (Fin n)) (z : SchubertFrameEntry S T → ℂ) : Square n :=
  Matrix.of fun i j ↦ if h : ¬ (i ∉ T ∧ j ∈ S) then z ⟨(i, j), h⟩ else 0

/-- The rectangular block removes exactly `Tᶜ.card * S.card` parameters. -/
theorem card_schubertFrameEntry (S T : Finset (Fin n)) :
    Fintype.card (SchubertFrameEntry S T) = n*n - Tᶜ.card*S.card := by
  let P (p : Fin n × Fin n) : Prop := p.1 ∉ T ∧ p.2 ∈ S
  have hP : Fintype.card {p // P p} = Tᶜ.card * S.card := by
    let e : {p // P p} ≃ ↥(Tᶜ : Finset (Fin n)) × S := {
      toFun := fun p ↦ (⟨p.val.1, Finset.mem_compl.mpr p.property.1⟩, ⟨p.val.2, p.property.2⟩)
      invFun := fun p ↦ ⟨(p.1.val, p.2.val), Finset.mem_compl.mp p.1.property, p.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  change Fintype.card {p // ¬ P p} = _
  rw [Fintype.card_subtype_compl P, Fintype.card_prod, Fintype.card_fin, hP]

private theorem entry_eq_zero_of_map_flagCoordinateSubspace_le {S T : Finset (Fin n)} (H : Square n)
    (hH : (flagCoordinateSubspace S).map H.mulVecLin ≤ flagCoordinateSubspace T)
    {i j : Fin n} (hi : i ∉ T) (hj : j ∈ S) : H i j = 0 := by
  let x : Vectors n := Pi.single j 1
  have hx : x ∈ flagCoordinateSubspace S := (mem_flagCoordinateSubspace _ _).mpr (fun k hk ↦ by
    have hne : k ≠ j := fun he ↦ hk (he.symm ▸ hj)
    exact Pi.single_eq_of_ne hne _)
  have hy : H.mulVecLin x ∈ flagCoordinateSubspace T := hH (Submodule.mem_map_of_mem hx)
  have hz := (mem_flagCoordinateSubspace _ _).mp hy i hi
  change (H *ᵥ Pi.single j 1) i = 0 at hz
  rwa [Matrix.mulVec_single_one, Matrix.col_apply] at hz

/-- Any map sending an exact Schubert cell plane into another has the
indicated polynomial block factorization. -/
theorem exists_schubertCellFrameParameters {S T : Finset (Fin n)}
    (W : CoordinateSchubertCell S) (Z : CoordinateSchubertCell T) (M : Square n)
    (hM : W.val.map M.mulVecLin ≤ Z.val) :
    ∃ (a : SchubertFreeEntry S → ℂ) (b : SchubertFreeEntry T → ℂ) (z : SchubertFrameEntry S T → ℂ),
      (schubertCellMatrix S a).mulVecLin.range = W.val ∧
      (schubertCellMatrix T b).mulVecLin.range = Z.val ∧
      M = schubertCellShear T b * schubertFrameBlockMatrix S T z * (1 - schubertCellShearPart S a) := by
  let a := (coordinateSchubertCellEquiv S).symm W
  let b := (coordinateSchubertCellEquiv T).symm Z
  have ha : (schubertCellMatrix S a).mulVecLin.range = W.val :=
    congrArg Subtype.val ((coordinateSchubertCellEquiv S).apply_symm_apply W)
  have hb : (schubertCellMatrix T b).mulVecLin.range = Z.val :=
    congrArg Subtype.val ((coordinateSchubertCellEquiv T).apply_symm_apply Z)
  let P := schubertCellShear S a
  let Q := schubertCellShear T b
  let Q' : Square n := 1 - schubertCellShearPart T b
  let H := Q' * M * P
  have hHS : (flagCoordinateSubspace S).map H.mulVecLin = (W.val.map M.mulVecLin).map Q'.mulVecLin := by
    dsimp only [H]
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, Submodule.map_comp, Submodule.map_comp]
    change (((flagCoordinateSubspace S).map (schubertCellShear S a).mulVecLin).map _).map _ = _
    rw [map_flagCoordinateSubspace_schubertCellShear, ha]
  have hHZ : Z.val.map Q'.mulVecLin = flagCoordinateSubspace T := by
    rw [← hb, ← map_flagCoordinateSubspace_schubertCellShear, ← Submodule.map_comp, ← Matrix.mulVecLin_mul]
    change (flagCoordinateSubspace T).map ((1 - schubertCellShearPart T b) * schubertCellShear T b).mulVecLin = _
    rw [sub_mul_schubertCellShear, Matrix.mulVecLin_one, Submodule.map_id]
  have hH : (flagCoordinateSubspace S).map H.mulVecLin ≤ flagCoordinateSubspace T := by
    rw [hHS, ← hHZ]
    exact Submodule.map_mono hM
  let z : SchubertFrameEntry S T → ℂ := fun p ↦ H p.val.1 p.val.2
  have hZ : schubertFrameBlockMatrix S T z = H := by
    ext i j
    by_cases h : i ∉ T ∧ j ∈ S
    · simp [schubertFrameBlockMatrix, h, entry_eq_zero_of_map_flagCoordinateSubspace_le H hH h.1 h.2]
    · simp [schubertFrameBlockMatrix, h, z]
  refine ⟨a, b, z, ha, hb, ?_⟩
  rw [hZ]
  symm
  calc
    Q * H * (1 - schubertCellShearPart S a) =
        (Q * Q') * M * (P * (1 - schubertCellShearPart S a)) := by simp [H, mul_assoc]
    _ = M := by
      simp only [Q, Q', P, schubertCellShear_mul_sub, one_mul, mul_one]

end QtSelection.LR.Horn
