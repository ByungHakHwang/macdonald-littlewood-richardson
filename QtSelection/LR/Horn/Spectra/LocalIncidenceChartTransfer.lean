import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Transport of local inverse charts across open subspaces

A homeomorphism between two open subspaces that respects their
projections transfers a local inverse at the corresponding points.
-/

noncomputable section

open Set Topology

namespace QtSelection.LR.Horn

variable {X Z Y : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]

/-- Transfer a local inverse of the parameter projection via a
homeomorphism of open subspaces. -/
theorem exists_openPartialHomeomorph_of_open_subtype_homeomorph
    {s : Set X} {t : Set Z} (hs : IsOpen s) (ht : IsOpen t) (e : s ≃ₜ t)
    (f : X → Y) (g : Z → Y) (he : ∀ x : s, g (e x).val = f x.val)
    (x₀ : s) (U : OpenPartialHomeomorph X Y) (hx₀ : x₀.val ∈ U.source) (hU : EqOn U f U.source) :
    ∃ V : OpenPartialHomeomorph Z Y, (e x₀).val ∈ V.source ∧ EqOn V g V.source := by
  let _ : Nonempty s := ⟨x₀⟩
  let _ : Nonempty t := ⟨e x₀⟩
  let I := hs.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (fun z : s ↦ z.val)
  let J := ht.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (fun z : t ↦ z.val)
  let V := ((J.symm.trans e.symm.toOpenPartialHomeomorph).trans I).trans U
  have hZ : e x₀ ∈ J.source := by simp [J]
  have ht₀ : (e x₀).val ∈ J.target := J.map_source hZ
  have hJ₀ : J.symm (e x₀).val = e x₀ := J.left_inv hZ
  refine ⟨V, ?_, ?_⟩
  · simpa [V, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_apply, ht₀, hJ₀, I] using hx₀
  · intro z hz
    have hz' := hz
    simp only [V, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_apply,
      mem_inter_iff, mem_preimage, OpenPartialHomeomorph.symm_source] at hz'
    have hJ : (J.symm z).val = z := J.right_inv hz'.1.1.1
    change U (e.symm (J.symm z)).val = g z
    exact (hU hz'.2).trans ((he (e.symm (J.symm z))).symm.trans (by rw [e.apply_symm_apply, hJ]))

end QtSelection.LR.Horn
