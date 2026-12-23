import QtSelection.LR.Hive.Measure.ExtremalPrivateEdges
import QtSelection.LR.Hive.Measure.LatticeRootEdges

/-!
# Realizing the supports of extremal root edges

Root readings determine extremal supports once every root's descendants
admit a balanced measure. The root then separates its extremal support
from every other support, giving the extremal-ray formula for the face.
-/

namespace QtSelection.LR.Hive.Measure.PositiveLatticeMeasure

open Saturation

variable {n : ℕ}

/-- Each root and all its descendants form a supported balanced measure. -/
def RootDescendantsRealizable (m : PositiveLatticeMeasure n) : Prop :=
  ∀ i, m.IsRootEdge i → ∃ d : PositiveLatticeMeasure n, d.support = {j | m.Reaches i j}

private theorem transfer_preserves_supported_edge {m d : PositiveLatticeMeasure n}
    (hSupport : d.support ⊆ m.support) {i j : DensityIndex n}
    (h : m.TransfersTo i j) (hi : i ∈ d.support) : j ∈ d.support := by
  rcases h with ⟨_, p, e, f, he, hf, hTransfer⟩
  have hZero (a : VertexHalfEdge EdgeOrientation) (h : m.val.vertexHalfEdgeWeight p a = 0) :
      d.val.vertexHalfEdgeWeight p a = 0 := by
    unfold LatticeDensities.vertexHalfEdgeWeight at h ⊢
    cases hIndex : vertexHalfEdgeIndex p a with
    | none => rfl
    | some k =>
      rw [hIndex, Option.elim_some] at h
      change d.val.atIndex k = 0
      by_contra hc
      exact hSupport (show k ∈ d.support from hc) h
  have hLe := (hTransfer.of_support_subset hZero).le
    (LatticeDensities.vertexHalfEdgeWeight_balanced d.property.1 d.property.2.1 p)
    (d.vertexHalfEdgeWeight_nonnegative p)
  simp only [LatticeDensities.vertexHalfEdgeWeight, he, hf, Option.elim_some] at hLe
  have hPos : 0 < d.val.atIndex i := lt_of_le_of_ne (d.nonnegative_atIndex.2 i)
    (Ne.symm (show d.val.atIndex i ≠ 0 from hi))
  exact (hPos.trans_le hLe).ne'

/-- Every supported submeasure carrying the root edge carries all its descendants. -/
theorem support_contains_reaches {m d : PositiveLatticeMeasure n} (hSupport : d.support ⊆ m.support)
    {i j : DensityIndex n} (h : m.Reaches i j) (hi : i ∈ d.support) : j ∈ d.support := by
  induction h with
  | refl => exact hi
  | tail _ hStep ih => exact transfer_preserves_supported_edge hSupport hStep ih

private theorem support_eq_of_extremal_reaches {m e d : PositiveLatticeMeasure n}
    (hExt : e.IsExtremal) (hSupport : e.support ⊆ m.support)
    {i : DensityIndex n} (hi : i ∈ e.support) (hd : d.support = {j | m.Reaches i j}) :
    e.support = {j | m.Reaches i j} := by
  have hSubset : d.support ⊆ e.support := by
    rw [hd]
    exact fun _ hPath ↦ support_contains_reaches hSupport hPath hi
  have hD : (d.val.atIndex : DensityIndex n → ℝ) ≠ 0 := by
    intro h
    have hm : i ∈ d.support := hd.symm ▸ (show i ∈ {j | m.Reaches i j} from .refl)
    exact hm (congrFun h i)
  let _ := Fintype.ofFinite (DensityIndex n)
  have hMinimal := (Orthant.extremal_iff_no_strictly_smaller_support _ e.nonnegative_atIndex
    hExt.1).mp (e.isExtremal_iff_orthant.mp hExt)
  have hEqual : d.support = e.support := by
    by_contra hNe
    exact hMinimal d.val.atIndex d.nonnegative_atIndex hD (ssubset_of_subset_of_ne hSubset hNe)
  exact hEqual.symm.trans hd

/-- A realizing measure for each root's descendants makes root readings
separate extremal rays, provided root readings detect signed directions. -/
theorem hasSeparatingExtremalEdges_of_rootDescendantsRealizable (m : PositiveLatticeMeasure n)
    (hRead : ∀ v : DensityIndex n → ℝ, v ∈ m.supportedDirections →
      (∀ i, m.IsRootEdge i → v i = 0) → v = 0)
    (hRoot : m.RootDescendantsRealizable) : m.HasSeparatingExtremalEdges := by
  classical
  intro A
  let e := m.extremalRepresentative A
  have hExt : e.IsExtremal := m.isExtremal_extremalRepresentative A
  have hA : e.support = (A : Set (DensityIndex n)) := m.support_extremalRepresentative A
  have hSub : e.support ⊆ m.support := hA ▸ A.property.1
  have hv : e.val.atIndex ∈ m.supportedDirections := ⟨e.nonnegative_atIndex.1, hSub⟩
  obtain ⟨i, hi, hiNe⟩ : ∃ i, m.IsRootEdge i ∧ e.val.atIndex i ≠ 0 := by
    by_contra! he
    exact hExt.1 (hRead _ hv he)
  obtain ⟨d, hd⟩ := hRoot i hi
  have hA' := support_eq_of_extremal_reaches hExt hSub hiNe hd
  refine ⟨i, hA ▸ (show i ∈ e.support from hiNe), ?_⟩
  intro B hBA hiB
  let f := m.extremalRepresentative B
  have hB : f.support = (B : Set (DensityIndex n)) := m.support_extremalRepresentative B
  have hB' := support_eq_of_extremal_reaches (m.isExtremal_extremalRepresentative B)
    (hB ▸ B.property.1) (show i ∈ f.support by rwa [hB]) hd
  exact hBA (Subtype.ext (hB.symm.trans (hB'.trans (hA'.symm.trans hA))))

end QtSelection.LR.Hive.Measure.PositiveLatticeMeasure
