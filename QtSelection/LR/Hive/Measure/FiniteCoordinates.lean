import QtSelection.LR.Hive.Measure.Correspondence

/-!
# Finite coordinates for extremal lattice measures

The bounded-edge and exit-ray densities identify the space of signed
balanced lattice measures with a subspace of a finite coordinate space.
Nonnegative measures form the intersection with its coordinate orthant.
-/

namespace QtSelection.LR.Hive.Measure

variable {n : ℕ}

private def DensityIndex.key : DensityIndex n → Fin 6 × Fin (n + 1) × Fin (n + 1)
  | .vertical j i hj hi => (0, ⟨j, by omega⟩, ⟨i, by omega⟩)
  | .horizontal j i hj hi => (1, ⟨j, by omega⟩, ⟨i, by omega⟩)
  | .diagonal j i hj hi => (2, ⟨j, by omega⟩, ⟨i, by omega⟩)
  | .rayLeft i hi => (3, 0, ⟨i, by omega⟩)
  | .rayRight i hi => (4, 0, ⟨i, by omega⟩)
  | .rayDiagonal i hi => (5, 0, ⟨i, by omega⟩)

instance : Finite (DensityIndex n) := by
  apply Finite.of_injective DensityIndex.key
  intro a b
  cases a <;> cases b <;> simp [DensityIndex.key, Fin.mk.injEq]

private theorem valueAt_add (f g : Vertex n → ℝ) (j i : ℕ) :
    valueAt (f + g) j i = valueAt f j i + valueAt g j i := by
  simp only [valueAt]
  split_ifs <;> simp

private theorem valueAt_smul (c : ℝ) (f : Vertex n → ℝ) (j i : ℕ) :
    valueAt (c • f) j i = c * valueAt f j i := by
  simp only [valueAt]
  split_ifs <;> simp

/-- The simultaneous bounded-edge and exit-ray density map on labels. -/
def densityLinear (n : ℕ) : (Vertex n → ℝ) →ₗ[ℝ] (DensityIndex n → ℝ) where
  toFun := density
  map_add' f g := by
    funext d
    cases d <;> simp only [density, verticalDensity, horizontalDensity, diagonalDensity,
      verticalSlack, horizontalSlack, diagonalSlack, leftRay, rightRay, diagonalRay,
      leftPart, rightPart, outputPart, Pi.add_apply, valueAt_add] <;>
      split_ifs <;> ring
  map_smul' c f := by
    funext d
    cases d <;> simp only [density, verticalDensity, horizontalDensity, diagonalDensity,
      verticalSlack, horizontalSlack, diagonalSlack, leftRay, rightRay, diagonalRay,
      leftPart, rightPart, outputPart, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, valueAt_smul] <;>
      split_ifs <;> ring

@[simp] theorem densityLinear_apply (f : Vertex n → ℝ) (d : DensityIndex n) :
    densityLinear n f d = density f d := rfl

/-- The label subspace with the prescribed zero at the origin. -/
def normalizedLabelSubmodule (n : ℕ) : Submodule ℝ (Vertex n → ℝ) :=
  (LinearMap.proj (Vertex.origin n)).ker

@[simp] theorem mem_normalizedLabelSubmodule {f : Vertex n → ℝ} :
    f ∈ normalizedLabelSubmodule n ↔ f (Vertex.origin n) = 0 := Iff.rfl

/-- The subspace of finite signed density vectors satisfying lattice balance. -/
def latticeDensitySubmodule (n : ℕ) : Submodule ℝ (DensityIndex n → ℝ) :=
  (normalizedLabelSubmodule n).map (densityLinear n)

/-- The density map determines a normalized label at every lattice vertex. -/
theorem density_inj_of_normalized {f g : Vertex n → ℝ}
    (hf : f (Vertex.origin n) = 0) (hg : g (Vertex.origin n) = 0)
    (h : density f = density g) : f = g := by
  apply eq_of_inputRays_of_horizontalDensities (hf.trans hg.symm)
  · intro i _ hi
    exact congrFun h (.rayLeft i hi)
  · intro i _ hi
    exact congrFun h (.rayRight i hi)
  · intro j i hj hi
    exact congrFun h (.horizontal j i hj hi.le)

/-- The linear image description is exactly the native supported and balanced
raw data read on its admissible edges and rays. -/
theorem mem_latticeDensitySubmodule_iff {x : DensityIndex n → ℝ} :
    x ∈ latticeDensitySubmodule n ↔ ∃ d : LatticeDensities ℝ,
      d.Supported n ∧ d.Balanced n ∧ d.atIndex = x := by
  constructor
  · rintro ⟨f, _, rfl⟩
    refine ⟨LatticeDensities.fromLabels f, LatticeDensities.supported_fromLabels f,
      LatticeDensities.balanced_fromLabels f, ?_⟩
    funext i
    exact LatticeDensities.fromLabels_atIndex f i
  · rintro ⟨d, hSupported, hBalanced, rfl⟩
    let e := LatticeDensities.normalizedLabelsEquiv n ℝ
    let m : {d : LatticeDensities ℝ // d.Supported n ∧ d.Balanced n} := ⟨d, hSupported, hBalanced⟩
    refine ⟨(e.symm m).val, (e.symm m).property, ?_⟩
    have heq : LatticeDensities.fromLabels (e.symm m).val = d := congrArg Subtype.val (e.apply_symm_apply m)
    funext i
    rw [densityLinear_apply, ← LatticeDensities.fromLabels_atIndex, heq]

/-- Equality on the admissible finite index set determines supported raw data. -/
theorem LatticeDensities.eq_of_atIndex_eq {R : Type*} [AddCommGroup R]
    {d e : LatticeDensities R} (hd : d.Supported n) (he : e.Supported n)
    (h : (d.atIndex : DensityIndex n → R) = e.atIndex) : d = e := by
  ext j i
  · by_cases hi : j ≤ i ∧ i < n
    · exact congrFun h (.vertical j i hi.1 hi.2)
    · rw [hd.vertical_zero _ _ hi, he.vertical_zero _ _ hi]
  · by_cases hi : j < i ∧ i ≤ n
    · exact congrFun h (.horizontal j i hi.1 hi.2)
    · rw [hd.horizontal_zero _ _ hi, he.horizontal_zero _ _ hi]
  · by_cases hi : j ≤ i ∧ i < n
    · exact congrFun h (.diagonal j i hi.1 hi.2)
    · rw [hd.diagonal_zero _ _ hi, he.diagonal_zero _ _ hi]
  · by_cases hj : j ≤ n
    · exact congrFun h (.rayLeft j hj)
    · rw [hd.leftExit_zero _ (lt_of_not_ge hj), he.leftExit_zero _ (lt_of_not_ge hj)]
  · by_cases hj : j ≤ n
    · exact congrFun h (.rayRight j hj)
    · rw [hd.rightExit_zero _ (lt_of_not_ge hj), he.rightExit_zero _ (lt_of_not_ge hj)]
  · by_cases hj : j ≤ n
    · exact congrFun h (.rayDiagonal j hj)
    · rw [hd.diagonalExit_zero _ (lt_of_not_ge hj), he.diagonalExit_zero _ (lt_of_not_ge hj)]

/-- A finite vector represents a nonnegative balanced lattice measure exactly
when it lies in the subspace and is coordinatewise nonnegative. -/
theorem exists_positiveLatticeMeasure_atIndex_iff {x : DensityIndex n → ℝ} :
    (∃ d : PositiveLatticeMeasure n, d.val.atIndex = x) ↔ x ∈ latticeDensitySubmodule n ∧ 0 ≤ x := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨mem_latticeDensitySubmodule_iff.mpr ⟨d.val, d.property.1, d.property.2.1, rfl⟩, d.property.2.2⟩
  · rintro ⟨hx, hNonnegative⟩
    obtain ⟨d, hd, hb, rfl⟩ := mem_latticeDensitySubmodule_iff.mp hx
    exact ⟨⟨d, hd, hb, hNonnegative⟩, rfl⟩

/-- In density coordinates, the minimal face is the nonnegative balanced
vectors supported on the edges and rays of its base hive. -/
theorem densityLinear_image_activeFace {f : Vertex n → ℝ} (hf : f ∈ Cone.positiveHiveLabels n) :
    densityLinear n '' Cone.activeFace (Cone.hiveConstraint n) f =
      {x | x ∈ latticeDensitySubmodule n ∧ 0 ≤ x ∧ Function.support x ⊆ support f} := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, (Cone.mem_positiveHiveLabels_iff.mp hg.1).1, rfl⟩, density_nonnegative hg.1,
      (mem_activeFace_iff_support_subset hf hg.1).mp hg⟩
  · rintro ⟨⟨g, hg₀, rfl⟩, hNonnegative, hSupport⟩
    have hg : g ∈ Cone.positiveHiveLabels n :=
      (mem_positiveHiveLabels_iff_density_nonnegative hg₀).mpr hNonnegative
    exact ⟨g, (mem_activeFace_iff_support_subset hf hg).mpr hSupport, rfl⟩

/-- Passing to density coordinates preserves the dimension of every
linear subspace of normalized labellings. -/
theorem finrank_map_densityLinear_eq_of_le_normalized (V : Submodule ℝ (Vertex n → ℝ))
    (hV : V ≤ normalizedLabelSubmodule n) :
    Module.finrank ℝ (V.map (densityLinear n)) = Module.finrank ℝ V := by
  let L := (densityLinear n).comp V.subtype
  have hL : Function.Injective L := by
    intro p q h
    exact Subtype.ext (density_inj_of_normalized (hV p.property) (hV q.property) h)
  have hRange : L.range = V.map (densityLinear n) := by
    rw [show L = (densityLinear n).comp V.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
  rw [← hRange]
  exact (LinearEquiv.ofInjective L hL).finrank_eq.symm

end QtSelection.LR.Hive.Measure
