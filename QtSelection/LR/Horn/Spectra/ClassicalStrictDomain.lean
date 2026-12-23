import QtSelection.LR.Horn.Spectra.HornStrictSeed
import QtSelection.LR.Horn.Spectra.HornTraceChart

/-!
# Strict and weak classical Horn inequalities

The strictly ordered output lists satisfying every classical Horn inequality
strictly form an open convex domain in the fixed-trace chart. Realizations
on the strict domains imply the criterion for all sorted lists by closedness.
-/

noncomputable section

open Filter Set
open scoped Convex Topology

namespace QtSelection.LR.Horn

/-- Strictly decreasing output lists satisfying the strict upper tests. -/
def classicalStrictDomain {n : ℕ} (α β : Fin (n + 1) → ℝ) (t : ℝ) :
    Set (HornTraceCoordinate n) :=
  {z | StrictAnti (hornTraceChart t z) ∧ StrictClassicalInequalities α β (hornTraceChart t z)}

theorem isOpen_classicalStrictDomain {n : ℕ} (α β : Fin (n + 1) → ℝ) (t : ℝ) :
    IsOpen (classicalStrictDomain α β t) := by
  let Test := {w : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) × Finset (Fin (n + 1)) //
    w.1.card = w.2.2.card ∧ w.2.1.card = w.2.2.card ∧ 0 < w.2.2.card ∧
      w.2.2.card < n + 1 ∧ 0 < coefficient (pi w.1) (pi w.2.1) (pi w.2.2)}
  let ordered (i : Fin n) : Set (HornTraceCoordinate n) :=
    {z | hornTraceChart t z i.succ < hornTraceChart t z i.castSucc}
  let tested (w : Test) : Set (HornTraceCoordinate n) :=
    {z | hornPartialTrace w.val.2.2 (hornTraceChart t z) <
      (∑ i ∈ w.val.1, α i) + ∑ j ∈ w.val.2.1, β j}
  have hEq : classicalStrictDomain α β t = (⋂ i, ordered i) ∩ ⋂ w, tested w := by
    ext z
    simp only [classicalStrictDomain, mem_ofPred_eq, mem_inter_iff, mem_iInter, ordered, tested,
      Fin.strictAnti_iff_succ_lt, and_congr_right_iff]
    intro _
    refine ⟨fun h w ↦ h _ _ _ w.property.1 w.property.2.1 w.property.2.2.1
      w.property.2.2.2.1 w.property.2.2.2.2, ?_⟩
    intro h I J K hI hJ hK hProper hLR
    exact h ⟨(I, J, K), hI, hJ, hK, hProper, hLR⟩
  rw [hEq]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
      ((continuous_apply i.succ).comp (continuous_hornTraceChart t))
      ((continuous_apply i.castSucc).comp (continuous_hornTraceChart t))
  · exact isOpen_iInter_of_finite fun w ↦ isOpen_lt
      ((hornPartialTrace w.val.2.2).continuous_of_finiteDimensional.comp (continuous_hornTraceChart t))
      continuous_const

theorem convex_classicalStrictDomain {n : ℕ} (α β : Fin (n + 1) → ℝ) (t : ℝ) :
    Convex ℝ (classicalStrictDomain α β t) := by
  intro z hz x hx a b ha hb hab
  obtain ⟨hzOrder, hzTests⟩ := hz
  obtain ⟨hxOrder, hxTests⟩ := hx
  change StrictAnti (hornTraceChart t (a • z + b • x)) ∧
    StrictClassicalInequalities α β (hornTraceChart t (a • z + b • x))
  rw [hornTraceChart_affine t z x hab]
  refine ⟨fun _ _ hij ↦ affine_lt ha hb hab (hzOrder hij) (hxOrder hij), ?_⟩
  intro I J K hI hJ hK hProper hLR
  rw [sum_weighted_add]
  have h := affine_lt ha hb hab (hzTests I J K hI hJ hK hProper hLR)
    (hxTests I J K hI hJ hK hProper hLR)
  rwa [← add_mul, hab, one_mul] at h

/-- Any weak Horn triple is the limit of strictly ordered triples satisfying
the strict tests. A fixed strict Hermitian triple supplies the perturbation. -/
theorem hermitianSpectra_of_classicalInequalities_of_strict {n : ℕ}
    (hStrict : ∀ α β γ : Fin (n + 1) → ℝ, StrictAnti α → StrictAnti β → StrictAnti γ →
      TraceCondition α β γ → StrictClassicalInequalities α β γ → HermitianSpectra α β γ)
    {α β γ : Fin (n + 1) → ℝ} (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hTrace : TraceCondition α β γ) (hTests : ClassicalInequalities α β γ) :
    HermitianSpectra α β γ := by
  let s (i : Fin (n + 1)) : ℝ := -(i.val : ℝ)
  have hs : StrictAnti s := fun _ _ hij ↦ neg_lt_neg (by exact_mod_cast hij)
  obtain ⟨g, hg, hSeed, hgTests, _⟩ :=
    exists_hermitianSpectra_strictClassicalInequalities (Nat.succ_pos n) hs hs
  let T := (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)
  let C : Set T := {v | HermitianSpectra v.1 v.2.1 v.2.2}
  let P : T := (α, β, γ)
  let Q : T := (s, s, g)
  have hSeg : openSegment ℝ P Q ⊆ C := by
    rintro _ ⟨a, b, ha, hb, _, rfl⟩
    let α' := a • α + b • s
    let β' := a • β + b • s
    let γ' := a • γ + b • g
    change HermitianSpectra α' β' γ'
    have hTrace' : TraceCondition α' β' γ' := by
      have hSeedTrace := hermitianSpectra_trace hSeed
      unfold TraceCondition at hSeedTrace hTrace ⊢
      simp only [α', β', γ', sum_weighted_add]
      linear_combination a * hTrace + b * hSeedTrace
    apply hStrict α' β' γ'
      (fun _ _ hij ↦ weighted_add_lt ha.le hb (hα hij.le) (hs hij))
      (fun _ _ hij ↦ weighted_add_lt ha.le hb (hβ hij.le) (hs hij))
      (fun _ _ hij ↦ weighted_add_lt ha.le hb (hγ hij.le) (hg hij)) hTrace'
    intro I J K hI hJ hK hProper hLR
    have h := weighted_add_lt ha.le hb (hTests I J K hI hJ hK hProper hLR)
      (hgTests I J K hI hJ hK hProper hLR)
    change (∑ k ∈ K, γ' k) < (∑ i ∈ I, α' i) + ∑ j ∈ J, β' j
    simp only [α', β', γ', sum_weighted_add]
    linarith only [h]
  exact closure_minimal hSeg (isClosed_hermitianSpectra (n + 1))
    (segment_subset_closure_openSegment (left_mem_segment ℝ P Q))

end QtSelection.LR.Horn
