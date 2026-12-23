import QtSelection.LR.Hive.Measure.OutputRankExtremalFormula

/-!
# The unique extremal decomposition of the output-rank measure

An extremal support has a separating edge. The attachment readings
remain independent, and every measure on the same support has a unique
strictly positive expansion in chosen extremal representatives.
-/

namespace QtSelection.LR.Hive.Measure

variable {lam mu nu : YoungDiagram}

/-- Each extremal support has an edge or ray absent from the other supports. -/
theorem outputRankLatticeMeasure_hasSeparatingExtremalEdges (hOne : coefficient lam mu nu = 1) :
    (outputRankLatticeMeasure hOne).HasSeparatingExtremalEdges :=
  (finrank_cappedBoundaryDirections_eq_card_extremalSupports_iff_separatingEdges hOne).mp
    (finrank_cappedBoundaryDirections_eq_card_outputRankExtremalSupports hOne)

/-- The interior of the support cone is exactly the set of positive,
uniquely determined sums of extremal measures on that support. -/
theorem outputRankLatticeMeasure_support_eq_iff_existsUnique_positive_extremal_decomposition
    (hOne : coefficient lam mu nu = 1) (d : PositiveLatticeMeasure (nu.colLen 0)) :
    let m := outputRankLatticeMeasure hOne
    d.support = m.support ↔ ∃! c : m.ExtremalSupportIndex → ℝ,
      (∀ i, 0 < c i) ∧ (d.val.atIndex : DensityIndex (nu.colLen 0) → ℝ) =
        ∑ i, c i • (m.extremalRepresentative i).val.atIndex := by
  intro m
  have hSep : m.HasSeparatingExtremalEdges := outputRankLatticeMeasure_hasSeparatingExtremalEdges hOne
  apply m.support_eq_iff_existsUnique_positive_coefficients_of_extremal_family d m.extremalRepresentative
    (fun A ↦ (m.support_extremalRepresentative A).symm ▸ A.property.1)
    (m.linearIndependent_extremalRepresentatives_of_separatingEdges hSep)
  intro e he hSupport
  obtain ⟨A, hA, _⟩ := m.extremalRepresentative_complete e he hSupport
  exact ⟨A, hA⟩

/-- The extremal density vectors are still independent after restriction
to the actual attachment points of the output-rank measure. -/
theorem linearIndependent_outputRankExtremalAttachmentDensities (hOne : coefficient lam mu nu = 1)
    (hSize : 0 < nu.colLen 0) :
    let m := outputRankLatticeMeasure hOne
    LinearIndependent ℝ (fun A : m.ExtremalSupportIndex ↦
      fun a : {a // a ∈ m.val.attachmentIndices (nu.colLen 0)} ↦
        (m.extremalRepresentative A).val.attachmentRead a.val) := by
  let h := outputRankHive hOne
  have hu : Subsingleton (Fibre (boundary h)) := ⟨fun e f ↦ Subtype.ext
    ((outputRankHive_unique hOne (e.property.trans (outputRankHive_boundary hOne))).trans
      (outputRankHive_unique hOne (f.property.trans (outputRankHive_boundary hOne))).symm)⟩
  exact linearIndependent_extremalAttachmentDensities_of_separatingEdges hSize (outputRankHive_positive hOne)
    hu (outputRankLatticeMeasure_hasSeparatingExtremalEdges hOne)

end QtSelection.LR.Hive.Measure
