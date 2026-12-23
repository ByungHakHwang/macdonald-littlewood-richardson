import QtSelection.LR.Hive.Measure.FiniteCoordinates
import QtSelection.LR.Hive.Measure.Orthant

/-!
# Extremal nonnegative balanced lattice measures

Extremality in the native lattice model is extremality in the orthant of
balanced signed densities. Each nonnegative measure is a finite sum of
extremal measures on its support. The positive measures with a fixed
support span the space of balanced signed densities on that support.
-/

namespace QtSelection.LR.Hive.Measure

variable {n : ℕ}

namespace PositiveLatticeMeasure

/-- The nonzero bounded edges and exit rays of a lattice measure. -/
def support (m : PositiveLatticeMeasure n) : Set (DensityIndex n) :=
  Function.support m.val.atIndex

/-- A nonzero measure is extremal if every nonnegative balanced measure
bounded above by it is proportional to it. -/
def IsExtremal (m : PositiveLatticeMeasure n) : Prop :=
  (m.val.atIndex : DensityIndex n → ℝ) ≠ 0 ∧
    ∀ d : PositiveLatticeMeasure n, (∀ i : DensityIndex n, d.val.atIndex i ≤ m.val.atIndex i) →
      ∃ c : ℝ, 0 ≤ c ∧ (d.val.atIndex : DensityIndex n → ℝ) = c • m.val.atIndex

theorem nonnegative_atIndex (m : PositiveLatticeMeasure n) :
    Orthant.Nonnegative (latticeDensitySubmodule n) m.val.atIndex :=
  exists_positiveLatticeMeasure_atIndex_iff.mp ⟨m, rfl⟩

/-- Native extremality agrees with the extremal-ray condition on the
finite cone of nonnegative balanced coordinate vectors. -/
theorem isExtremal_iff_orthant (m : PositiveLatticeMeasure n) :
    m.IsExtremal ↔ Orthant.Extremal (latticeDensitySubmodule n) m.val.atIndex := by
  constructor
  · rintro ⟨hNonzero, hExt⟩
    refine ⟨m.nonnegative_atIndex, hNonzero, ?_⟩
    intro x hx hle
    obtain ⟨d, rfl⟩ := exists_positiveLatticeMeasure_atIndex_iff.mpr hx
    exact hExt d hle
  · rintro ⟨_, hNonzero, hExt⟩
    exact ⟨hNonzero, fun d hle ↦ hExt d.val.atIndex d.nonnegative_atIndex hle⟩

/-- Balanced signed densities whose support is contained in the support
of the given nonnegative measure. -/
def supportedDirections (m : PositiveLatticeMeasure n) : Submodule ℝ (DensityIndex n → ℝ) :=
  Orthant.supportedSubmodule (latticeDensitySubmodule n) m.support

/-- The extremal measures supported within the base support span precisely
the signed balanced directions on that support. -/
theorem span_extremalSupport_eq_supportedDirections (m : PositiveLatticeMeasure n) :
    Submodule.span ℝ {x | ∃ d : PositiveLatticeMeasure n,
      d.IsExtremal ∧ d.support ⊆ m.support ∧ d.val.atIndex = x} = m.supportedDirections := by
  let _ := Fintype.ofFinite (DensityIndex n)
  have hSet : {x | ∃ d : PositiveLatticeMeasure n,
      d.IsExtremal ∧ d.support ⊆ m.support ∧ d.val.atIndex = x} =
      {x | Orthant.Extremal (latticeDensitySubmodule n) x ∧ Function.support x ⊆ m.support} := by
    ext x
    constructor
    · rintro ⟨d, hExt, hs, rfl⟩
      exact ⟨d.isExtremal_iff_orthant.mp hExt, hs⟩
    · rintro ⟨hx, hs⟩
      obtain ⟨d, rfl⟩ := exists_positiveLatticeMeasure_atIndex_iff.mpr hx.1
      exact ⟨d, d.isExtremal_iff_orthant.mpr hx, hs, rfl⟩
  rw [hSet]
  exact Orthant.span_extremal_support_eq (latticeDensitySubmodule n) m.nonnegative_atIndex

/-- A finite independent family representing every extremal ray on the
given support counts the dimension of the supported balanced subspace. -/
theorem finrank_supportedDirections_eq_card_of_extremal_family (m : PositiveLatticeMeasure n)
    {I : Type*} [Fintype I] (d : I → PositiveLatticeMeasure n)
    (hExt : ∀ i, (d i).IsExtremal ∧ (d i).support ⊆ m.support)
    (hIndependent : LinearIndependent ℝ (fun i ↦ ((d i).val.atIndex : DensityIndex n → ℝ)))
    (hAll : ∀ e : PositiveLatticeMeasure n, e.IsExtremal → e.support ⊆ m.support →
      ∃ i : I, ∃ c : ℝ, (e.val.atIndex : DensityIndex n → ℝ) = c • (d i).val.atIndex) :
    Module.finrank ℝ m.supportedDirections = Fintype.card I := by
  let f : I → (DensityIndex n → ℝ) := fun i ↦ (d i).val.atIndex
  have hSpan : Submodule.span ℝ (Set.range f) = m.supportedDirections := by
    rw [← m.span_extremalSupport_eq_supportedDirections]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨d i, (hExt i).1, (hExt i).2, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨e, he, heSupport, rfl⟩
      obtain ⟨i, c, hScale⟩ := hAll e he heSupport
      rw [hScale]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self i))
  rw [← hSpan]
  exact finrank_span_eq_card hIndependent

/-- For an independent complete family of supported extremal rays, the
measures with exactly the base support are precisely the measures obtained
with strictly positive coefficients. Those coefficients are unique. -/
theorem support_eq_iff_existsUnique_positive_coefficients_of_extremal_family
    (m e : PositiveLatticeMeasure n) {I : Type*} [Fintype I] (d : I → PositiveLatticeMeasure n)
    (hSupport : ∀ i, (d i).support ⊆ m.support)
    (hIndependent : LinearIndependent ℝ (fun i ↦ ((d i).val.atIndex : DensityIndex n → ℝ)))
    (hAll : ∀ u : PositiveLatticeMeasure n, u.IsExtremal → u.support ⊆ m.support →
      ∃ i : I, ∃ c : ℝ, 0 < c ∧ (u.val.atIndex : DensityIndex n → ℝ) = c • (d i).val.atIndex) :
    e.support = m.support ↔ ∃! a : I → ℝ, (∀ i, 0 < a i) ∧
      (e.val.atIndex : DensityIndex n → ℝ) = ∑ i, a i • (d i).val.atIndex := by
  let _ := Fintype.ofFinite (DensityIndex n)
  let v : I → DensityIndex n → ℝ := fun i ↦ (d i).val.atIndex
  have hComplete (x : DensityIndex n → ℝ) (hx : Orthant.Extremal (latticeDensitySubmodule n) x)
      (hs : Function.support x ⊆ m.support) : ∃ i : I, ∃ c : ℝ, 0 < c ∧ x = c • v i := by
    obtain ⟨u, rfl⟩ := exists_positiveLatticeMeasure_atIndex_iff.mpr hx.1
    exact hAll u (u.isExtremal_iff_orthant.mpr hx) hs
  have hIff := Orthant.nonnegative_same_support_iff_exists_positive_coefficients_of_complete
    (latticeDensitySubmodule n) (y := (e.val.atIndex : DensityIndex n → ℝ)) m.nonnegative_atIndex
    (fun i ↦ ⟨(d i).nonnegative_atIndex, hSupport i⟩) hIndependent hComplete
  constructor
  · intro hs
    obtain ⟨a, hPositive, hSum⟩ := hIff.mp ⟨e.nonnegative_atIndex, hs⟩
    refine ⟨a, ⟨hPositive, hSum⟩, ?_⟩
    intro b hb
    funext i
    exact Fintype.linearIndependent_iffₛ.mp hIndependent b a (hb.2.symm.trans hSum) i
  · rintro ⟨a, ha, _⟩
    exact (hIff.mpr ⟨a, ha⟩).2

/-- The finite set of supports of extremal measures within this support. -/
abbrev ExtremalSupportIndex (m : PositiveLatticeMeasure n) :=
  Orthant.ExtremalSupports (latticeDensitySubmodule n) m.support

/-- Choose one nonnegative balanced measure on each extremal ray. -/
noncomputable def extremalRepresentative (m : PositiveLatticeMeasure n)
    (A : m.ExtremalSupportIndex) : PositiveLatticeMeasure n :=
  Classical.choose (exists_positiveLatticeMeasure_atIndex_iff.mpr
    (Orthant.extremal_extremalRepresentative (latticeDensitySubmodule n) A).1)

@[simp] theorem extremalRepresentative_atIndex (m : PositiveLatticeMeasure n)
    (A : m.ExtremalSupportIndex) : (m.extremalRepresentative A).val.atIndex =
      Orthant.extremalRepresentative (latticeDensitySubmodule n) A :=
  Classical.choose_spec (exists_positiveLatticeMeasure_atIndex_iff.mpr
    (Orthant.extremal_extremalRepresentative (latticeDensitySubmodule n) A).1)

theorem isExtremal_extremalRepresentative (m : PositiveLatticeMeasure n)
    (A : m.ExtremalSupportIndex) : (m.extremalRepresentative A).IsExtremal := by
  rw [isExtremal_iff_orthant, extremalRepresentative_atIndex]
  exact Orthant.extremal_extremalRepresentative (latticeDensitySubmodule n) A

@[simp] theorem support_extremalRepresentative (m : PositiveLatticeMeasure n)
    (A : m.ExtremalSupportIndex) : (m.extremalRepresentative A).support = (A : Set (DensityIndex n)) := by
  unfold support
  rw [extremalRepresentative_atIndex, Orthant.support_extremalRepresentative]

/-- Every support-contained extremal measure has a unique ray index in
the finite family. Representatives may use arbitrary positive scales. -/
theorem extremalRepresentative_complete (m e : PositiveLatticeMeasure n)
    (he : e.IsExtremal) (hs : e.support ⊆ m.support) :
    ∃! A : m.ExtremalSupportIndex, ∃ c : ℝ, 0 < c ∧
      (e.val.atIndex : DensityIndex n → ℝ) = c • (m.extremalRepresentative A).val.atIndex := by
  let _ := Fintype.ofFinite (DensityIndex n)
  simpa only [extremalRepresentative_atIndex] using
    Orthant.extremalRepresentative_complete (latticeDensitySubmodule n) (e.isExtremal_iff_orthant.mp he) hs

/-- Independence of the finite family indexed by all realized supports
suffices to identify its cardinal with the dimension of the support space. -/
theorem finrank_supportedDirections_eq_card_extremalSupports (m : PositiveLatticeMeasure n)
    (hIndependent : LinearIndependent ℝ
      (fun A : m.ExtremalSupportIndex ↦ ((m.extremalRepresentative A).val.atIndex : DensityIndex n → ℝ))) :
    Module.finrank ℝ m.supportedDirections = Fintype.card m.ExtremalSupportIndex := by
  refine m.finrank_supportedDirections_eq_card_of_extremal_family m.extremalRepresentative ?_ hIndependent ?_
  · intro A
    exact ⟨m.isExtremal_extremalRepresentative A, (m.support_extremalRepresentative A).symm ▸ A.property.1⟩
  · intro e he hs
    obtain ⟨A, ⟨c, _, h⟩, _⟩ := m.extremalRepresentative_complete e he hs
    exact ⟨A, c, h⟩

end PositiveLatticeMeasure

/-- The native support of the lattice measure of a positive hive agrees
with the support read from the density map on hive labels. -/
theorem support_positiveLabelsEquivLatticeMeasures (f : Cone.positiveHiveLabels n) :
    ((positiveLabelsEquivLatticeMeasures n) f).support = support f.val := by
  ext i
  change (LatticeDensities.fromLabels f.val).atIndex i ≠ 0 ↔ density f.val i ≠ 0
  rw [LatticeDensities.fromLabels_atIndex]

/-- The image of the hive face spans exactly the signed balanced lattice
directions supported on the hive's measure. -/
theorem span_densityLinear_image_activeFace_eq_supportedDirections (f : Cone.positiveHiveLabels n) :
    Submodule.span ℝ (densityLinear n '' Cone.activeFace (Cone.hiveConstraint n) f.val) =
      ((positiveLabelsEquivLatticeMeasures n) f).supportedDirections := by
  let _ := Fintype.ofFinite (DensityIndex n)
  rw [densityLinear_image_activeFace f.property, ← support_positiveLabelsEquivLatticeMeasures f]
  simpa only [Orthant.Nonnegative, and_assoc, PositiveLatticeMeasure.support,
    PositiveLatticeMeasure.supportedDirections] using Orthant.span_nonnegative_support_eq
      (latticeDensitySubmodule n) ((positiveLabelsEquivLatticeMeasures n) f).nonnegative_atIndex

end QtSelection.LR.Hive.Measure
