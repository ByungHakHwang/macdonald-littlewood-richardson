import QtSelection.LR.Hive.Measure.OutputRankMeasure

/-!
# Separating edges of supported extremal measures

An edge carried by exactly one extremal measure detects its coefficient
in any linear combination. The same coefficient is determined by the
attachment densities at a rigid hive.
-/

namespace QtSelection.LR.Hive.Measure

open Cone

variable {n : ℕ}

namespace PositiveLatticeMeasure

/-- Every supported extremal ray has an edge or ray absent from all the others. -/
def HasSeparatingExtremalEdges (m : PositiveLatticeMeasure n) : Prop :=
  ∀ A : m.ExtremalSupportIndex, ∃ i : DensityIndex n,
    i ∈ (A : Set (DensityIndex n)) ∧
    ∀ B : m.ExtremalSupportIndex, B ≠ A → i ∉ (B : Set (DensityIndex n))

theorem linearIndependent_extremalRepresentatives_of_separatingEdges (m : PositiveLatticeMeasure n)
    (hm : m.HasSeparatingExtremalEdges) :
    LinearIndependent ℝ (fun A : m.ExtremalSupportIndex ↦
      ((m.extremalRepresentative A).val.atIndex : DensityIndex n → ℝ)) := by
  classical
  apply Fintype.linearIndependent_iffₛ.mpr
  intro c d he A
  obtain ⟨i,hi,hOther⟩ := hm A
  have hA : (m.extremalRepresentative A).val.atIndex i ≠ 0 := by
    change i ∈ (m.extremalRepresentative A).support
    rwa [support_extremalRepresentative]
  have hZero (B : m.ExtremalSupportIndex) (hB : B ≠ A) :
      (m.extremalRepresentative B).val.atIndex i = 0 := by
    by_contra hn
    change i ∈ (m.extremalRepresentative B).support at hn
    rw [support_extremalRepresentative] at hn
    exact hOther B hB hn
  have hv := congrFun he i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hv
  have hSum (b : m.ExtremalSupportIndex → ℝ) :
      (∑ B, b B * (m.extremalRepresentative B).val.atIndex i) =
        b A * (m.extremalRepresentative A).val.atIndex i := by
    apply Finset.sum_eq_single A
    · intro B _ hB
      rw [hZero B hB,mul_zero]
    · simp
  rw [hSum c,hSum d] at hv
  exact (mul_left_inj' hA).mp hv

private theorem exists_pos_smul_extremalRepresentative_of_orthant (m : PositiveLatticeMeasure n)
    (z : DensityIndex n → ℝ) (hz : Orthant.Extremal (latticeDensitySubmodule n) z)
    (hs : Function.support z ⊆ m.support) :
    ∃ (B : m.ExtremalSupportIndex) (s : ℝ), 0 < s ∧ z = s • (m.extremalRepresentative B).val.atIndex := by
  obtain ⟨e,rfl⟩ := exists_positiveLatticeMeasure_atIndex_iff.mpr hz.1
  obtain ⟨B,⟨s,hs₀,hsE⟩,_⟩ := m.extremalRepresentative_complete e (e.isExtremal_iff_orthant.mpr hz) hs
  exact ⟨B,s,hs₀,hsE⟩

/-- An independent complete family of extremal rays has separating
edges. If a ray is supported on the sum of all the others, a small
multiple of it can be subtracted from that sum. -/
theorem hasSeparatingExtremalEdges_of_linearIndependent (m : PositiveLatticeMeasure n)
    (hLI : LinearIndependent ℝ (fun A : m.ExtremalSupportIndex ↦
      ((m.extremalRepresentative A).val.atIndex : DensityIndex n → ℝ))) :
    m.HasSeparatingExtremalEdges := by
  classical
  let _ := Fintype.ofFinite (DensityIndex n)
  let S := latticeDensitySubmodule n
  let W := m.supportedDirections
  let v (B : m.ExtremalSupportIndex) : DensityIndex n → ℝ := (m.extremalRepresentative B).val.atIndex
  have hV (B : m.ExtremalSupportIndex) : v B ∈ W := by
    refine ⟨(m.extremalRepresentative B).nonnegative_atIndex.1,?_⟩
    change (m.extremalRepresentative B).support ⊆ m.support
    rw [support_extremalRepresentative]
    exact B.property.1
  have hNonneg (B : m.ExtremalSupportIndex) : 0 ≤ v B := (m.extremalRepresentative B).nonnegative_atIndex.2
  intro A
  by_contra! hSep
  let c (B : m.ExtremalSupportIndex) : ℝ := if B = A then 0 else 1
  let y := ∑ B, c B • v B
  have hy : y ∈ W := W.sum_mem fun B _ ↦ W.smul_mem (c B) (hV B)
  have hc (B : m.ExtremalSupportIndex) : 0 ≤ c B := by by_cases h : B = A <;> simp [c,h]
  have hy₀ : 0 ≤ y := fun i ↦ by
    change 0 ≤ (∑ B, c B • v B) i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_nonneg (fun B _ ↦ mul_nonneg (hc B) (hNonneg B i))
  have hSub : Function.support (v A) ⊆ Function.support y := by
    intro i hi
    change i ∈ (m.extremalRepresentative A).support at hi
    rw [support_extremalRepresentative] at hi
    obtain ⟨B,hB,hiB⟩ := hSep i hi
    rw [← support_extremalRepresentative m B] at hiB
    have hVB : 0 < v B i := lt_of_le_of_ne (hNonneg B i) (Ne.symm hiB)
    have hSum := Finset.single_le_sum (f := fun D ↦ c D * v D i)
      (fun D _ ↦ mul_nonneg (hc D) (hNonneg D i)) (Finset.mem_univ B)
    simp only [c,ite_eq_right hB,one_mul] at hSum
    have hYi : y i = ∑ D, c D * v D i := by simp only [y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact (hVB.trans_le (hYi.symm ▸ hSum)).ne'
  obtain ⟨ε,hε,hεLe⟩ := Orthant.exists_pos_smul_le_of_support hy₀ hSub
  have hRest : y - ε • v A ∈ W := W.sub_mem hy (W.smul_mem ε (hV A))
  have hRest₀ : Orthant.Nonnegative S (y - ε • v A) := ⟨hRest.1,fun i ↦ sub_nonneg.mpr (hεLe i)⟩
  obtain ⟨d,hd,hD⟩ := Orthant.exists_nonnegative_coefficients_of_complete S hRest₀ hRest.2
    m.exists_pos_smul_extremalRepresentative_of_orthant
  have hEqual : y = Fintype.linearCombination ℝ v (Pi.single A ε + d) := by
    rw [map_add,Fintype.linearCombination_apply_single,Fintype.linearCombination_apply,← hD,add_sub_cancel]
  have hCoeff := hLI.fintypeLinearCombination_injective (show Fintype.linearCombination ℝ v c = _ from hEqual)
  have hAt : 0 = ε + d A := by
    simpa only [c,ite_eq_left rfl,Pi.add_apply,Pi.single_eq_same] using congrFun hCoeff A
  exact (add_pos_of_pos_of_nonneg hε (hd A)).ne' hAt.symm

/-- Separating edges characterize independence of the complete family
of supported extremal measures. -/
theorem hasSeparatingExtremalEdges_iff_linearIndependent (m : PositiveLatticeMeasure n) :
    m.HasSeparatingExtremalEdges ↔ LinearIndependent ℝ (fun A : m.ExtremalSupportIndex ↦
      ((m.extremalRepresentative A).val.atIndex : DensityIndex n → ℝ)) :=
  ⟨m.linearIndependent_extremalRepresentatives_of_separatingEdges,m.hasSeparatingExtremalEdges_of_linearIndependent⟩

/-- The signed support dimension equals the number of extremal classes
exactly when every class has a separating edge. -/
theorem finrank_supportedDirections_eq_card_extremalSupports_iff_separatingEdges (m : PositiveLatticeMeasure n) :
    Module.finrank ℝ m.supportedDirections = Fintype.card m.ExtremalSupportIndex ↔
    m.HasSeparatingExtremalEdges := by
  let _ := Fintype.ofFinite (DensityIndex n)
  let v (B : m.ExtremalSupportIndex) : DensityIndex n → ℝ := (m.extremalRepresentative B).val.atIndex
  have hSpan : Submodule.span ℝ (Set.range v) = m.supportedDirections := by
    apply Orthant.span_range_eq_of_complete _ m.nonnegative_atIndex ?_
      m.exists_pos_smul_extremalRepresentative_of_orthant
    intro B
    refine ⟨(m.extremalRepresentative B).nonnegative_atIndex.1,?_⟩
    change (m.extremalRepresentative B).support ⊆ m.support
    rw [support_extremalRepresentative]
    exact B.property.1
  rw [hasSeparatingExtremalEdges_iff_linearIndependent]
  change _ ↔ LinearIndependent ℝ v
  rw [linearIndependent_iff_card_eq_finrank_span]
  change _ ↔ Fintype.card m.ExtremalSupportIndex = Module.finrank ℝ (Submodule.span ℝ (Set.range v))
  rw [hSpan]
  exact eq_comm

/-- Separating edges give the exact number of extremal rays in the
signed supported direction space. -/
theorem finrank_supportedDirections_eq_card_extremalSupports_of_separatingEdges
    (m : PositiveLatticeMeasure n) (hm : m.HasSeparatingExtremalEdges) :
    Module.finrank ℝ m.supportedDirections = Fintype.card m.ExtremalSupportIndex :=
  m.finrank_supportedDirections_eq_card_extremalSupports
    (m.linearIndependent_extremalRepresentatives_of_separatingEdges hm)

end PositiveLatticeMeasure

/-- The capped LR face dimension is the number of extremal supports of the
output-rank measure if these supports have separating edges. -/
theorem finrank_cappedBoundaryDirections_eq_card_extremalSupports_of_separatingEdges
    {lam mu nu : YoungDiagram} (hOne : coefficient lam mu nu = 1)
    (hm : (outputRankLatticeMeasure hOne).HasSeparatingExtremalEdges) :
    Module.finrank ℝ (Inflation.cappedBoundaryDirectionSubmodule lam mu nu) =
      Fintype.card (outputRankLatticeMeasure hOne).ExtremalSupportIndex :=
  (finrank_cappedBoundaryDirections_eq_outputRankSupportedDirections hOne).trans
    ((outputRankLatticeMeasure hOne).finrank_supportedDirections_eq_card_extremalSupports_of_separatingEdges hm)

/-- The extremal interpretation of the capped face dimension reduces
exactly to separation of the canonical output-rank extremal classes. -/
theorem finrank_cappedBoundaryDirections_eq_card_extremalSupports_iff_separatingEdges
    {lam mu nu : YoungDiagram} (hOne : coefficient lam mu nu = 1) :
    Module.finrank ℝ (Inflation.cappedBoundaryDirectionSubmodule lam mu nu) =
      Fintype.card (outputRankLatticeMeasure hOne).ExtremalSupportIndex ↔
      (outputRankLatticeMeasure hOne).HasSeparatingExtremalEdges := by
  rw [finrank_cappedBoundaryDirections_eq_outputRankSupportedDirections hOne]
  exact (outputRankLatticeMeasure hOne).finrank_supportedDirections_eq_card_extremalSupports_iff_separatingEdges

/-- In a rigid hive, the attachment density vectors of the supported
extremal rays are independent once their separating edges are known. -/
theorem linearIndependent_extremalAttachmentDensities_of_separatingEdges
    (hn : 0 < n) {h : Hive n ℝ} (hp : h.val ∈ positiveHiveLabels n)
    (hu : Subsingleton (Fibre (boundary h)))
    (hm : ((positiveLabelsEquivLatticeMeasures n) ⟨h.val,hp⟩).HasSeparatingExtremalEdges) :
    let m := (positiveLabelsEquivLatticeMeasures n) ⟨h.val,hp⟩
    LinearIndependent ℝ (fun A : m.ExtremalSupportIndex ↦
      fun a : {a // a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n} ↦
        (m.extremalRepresentative A).val.attachmentRead a.val) := by
  dsimp only
  let f : positiveHiveLabels n := ⟨h.val,hp⟩
  let m := (positiveLabelsEquivLatticeMeasures n) f
  let K := activeKernel (hiveConstraint n) h.val
  have hLift (A : m.ExtremalSupportIndex) :
      ∃ v : K, LatticeDensities.fromLabels v.val = (m.extremalRepresentative A).val := by
    let d := m.extremalRepresentative A
    apply exists_activeDirection_of_signedSupported f d.val d.property.1 d.property.2.1
    intro i hi
    by_contra hc
    have hIn : i ∈ d.support := hc
    have hSupport : d.support ⊆ m.support := by rw [PositiveLatticeMeasure.support_extremalRepresentative]; exact A.property.1
    have hNe := hSupport hIn
    rw [support_positiveLabelsEquivLatticeMeasures] at hNe
    exact hNe hi
  choose v hv using hLift
  let F := (densityLinear n).comp K.subtype
  have hCoordinates (A : m.ExtremalSupportIndex) : F (v A) = (m.extremalRepresentative A).val.atIndex := by
    funext i
    rw [← hv A,LatticeDensities.fromLabels_atIndex]
    rfl
  have hLI : LinearIndependent ℝ (F ∘ v) := by
    simpa only [Function.comp_def,hCoordinates] using m.linearIndependent_extremalRepresentatives_of_separatingEdges hm
  have hAttach := linearIndependent_attachmentDirections hn hp hu v (LinearIndependent.of_comp F hLI)
  have hRead (A : m.ExtremalSupportIndex) (a : {a // a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n}) :
      (attachmentDirectionMap h ∘ v) A a = (m.extremalRepresentative A).val.attachmentRead a.val := by
    rw [← hv A,LatticeDensities.attachmentRead_eq_atIndex,LatticeDensities.fromLabels_atIndex]
    rfl
  simpa only [funext (fun A ↦ funext (hRead A))] using hAttach

end QtSelection.LR.Hive.Measure
