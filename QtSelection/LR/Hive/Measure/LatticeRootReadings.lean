import QtSelection.LR.Hive.Measure.Extremal
import QtSelection.LR.Hive.Measure.LatticeRootEdges

/-!
# Root readings determine a signed supported measure

The density after a transfer is the sum of its source and another
half-edge. The same equation holds on any signed supported direction.
The other summand has smaller base density, which gives the induction
that reads a signed measure from its roots.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

variable {n : ℕ}

private theorem exists_additive_companion {ι : Type*} {w : VertexHalfEdge ι → ℝ}
    {e f : VertexHalfEdge ι} (h : VertexHalfEdge.Transfers w e f) :
    ∃ g : VertexHalfEdge ι, ∀ v : VertexHalfEdge ι → ℝ, VertexHalfEdge.Balanced v →
      (∀ a, w a = 0 → v a = 0) → v f = v e + v g := by
  rcases e with ⟨s,i⟩
  rcases f with ⟨t,j⟩
  rcases h with ⟨hS,_,hZero⟩ | ⟨hS,hI,k,_,hZero⟩
  · change s = t at hS
    subst t
    refine ⟨(!s,j),fun v hBal hSupp ↦ ?_⟩
    have h0 := hSupp _ hZero
    cases s <;> have hF := hBal i j <;> simp only [Bool.not_false,Bool.not_true] at h0 ⊢ <;>
      linarith only [h0,hF]
  · change i = j at hI
    subst j
    have hSign : t = !s := by cases s <;> cases t <;> simp_all
    subst t
    refine ⟨(!s,k),fun v hBal hSupp ↦ ?_⟩
    have h0 := hSupp _ hZero
    cases s <;> have hF := hBal i k <;> simp only [Bool.not_false,Bool.not_true] at h0 ⊢ <;>
      linarith only [h0,hF]

private theorem zero_halfEdge_of_zero_base (m : PositiveLatticeMeasure n)
    (d : LatticeDensities ℝ) (h : Function.support (d.atIndex : DensityIndex n → ℝ) ⊆ m.support)
    (p : Vertex n) (e : VertexHalfEdge EdgeOrientation) (he : m.val.vertexHalfEdgeWeight p e = 0) :
    d.vertexHalfEdgeWeight p e = 0 := by
  unfold LatticeDensities.vertexHalfEdgeWeight at he ⊢
  cases hIndex : vertexHalfEdgeIndex p e with
  | none => rfl
  | some i =>
    change d.atIndex i = 0
    rw [hIndex] at he
    by_contra! hd
    exact h hd he

namespace PositiveLatticeMeasure

/-- Root edges determine every signed balanced density array supported
on the original measure. -/
theorem supportedDirection_eq_zero_of_rootEdge_readings (m : PositiveLatticeMeasure n)
    (v : DensityIndex n → ℝ) (hv : v ∈ m.supportedDirections)
    (hRoot : ∀ i, m.IsRootEdge i → v i = 0) : v = 0 := by
  obtain ⟨d,hSupported,hBalanced,rfl⟩ := mem_latticeDensitySubmodule_iff.mp hv.1
  let r (i j : DensityIndex n) := m.val.atIndex i < m.val.atIndex j
  let _ : IsTrans (DensityIndex n) r := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  let _ : Std.Irrefl r := ⟨fun _ ↦ lt_irrefl _⟩
  have hWellFounded := Finite.wellFounded_of_trans_of_irrefl r
  funext j
  apply hWellFounded.induction j
  intro j hPrev
  change d.atIndex j = 0
  by_cases hj : m.val.atIndex j = 0
  · by_contra! hNonzero
    exact hv.2 hNonzero hj
  · have hjPos := lt_of_le_of_ne (m.nonnegative_atIndex.2 j) (Ne.symm hj)
    obtain ⟨a,ha,hPath⟩ := m.exists_rootEdge_reaches hjPos
    have hAlong {b : DensityIndex n} (hb : m.Reaches a b) (hLe : m.val.atIndex b ≤ m.val.atIndex j) :
        d.atIndex b = 0 := by
      induction hb with
      | refl => exact hRoot a ha
      | @tail x y _ hStep ih =>
        have hAt := ih ((weight_le_of_transfersTo hStep).trans hLe)
        obtain ⟨hPos,p,e,f,he,hf,hTransfer⟩ := hStep
        obtain ⟨g,hAdd⟩ := exists_additive_companion hTransfer
        have hBase := hAdd (m.val.vertexHalfEdgeWeight p)
          (LatticeDensities.vertexHalfEdgeWeight_balanced m.property.1 m.property.2.1 p) (fun _ ↦ id)
        have hDir := hAdd (d.vertexHalfEdgeWeight p)
          (LatticeDensities.vertexHalfEdgeWeight_balanced hSupported hBalanced p)
          (fun a ↦ zero_halfEdge_of_zero_base m d hv.2 p a)
        unfold LatticeDensities.vertexHalfEdgeWeight at hBase hDir
        rw [he,hf] at hBase hDir
        cases hG : vertexHalfEdgeIndex p g with
        | none => simpa only [hG,Option.elim_none,Option.elim_some,add_zero,hAt] using hDir
        | some z =>
          simp only [hG,Option.elim_some] at hBase hDir
          have hz : r z j := by
            change m.val.atIndex z < m.val.atIndex j
            linarith only [hBase,hPos,hLe]
          rw [hDir,hAt,show d.atIndex z = 0 from hPrev z hz,add_zero]
    exact hAlong hPath le_rfl

end PositiveLatticeMeasure

end QtSelection.LR.Hive.Measure
