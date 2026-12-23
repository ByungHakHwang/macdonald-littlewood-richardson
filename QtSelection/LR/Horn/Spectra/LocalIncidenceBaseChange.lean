import QtSelection.LR.Horn.Spectra.CompactIncidenceSpecialization

/-!
# Local projection charts under continuous base change

A local inverse for an incidence projection pulls back along any
continuous parameter map. The source is the inverse image of the
original chart and the target is the inverse image of its target.
-/

noncomputable section

open Filter Set Topology

namespace QtSelection.LR.Horn

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

/-- Pull back a local inverse of an incidence projection. -/
theorem exists_openPartialHomeomorph_compactIncidenceBaseChange
    (C : Set (X × Y)) (g : T → Y) (hg : Continuous g)
    (q₀ : compactIncidenceBaseChange C g) (U : OpenPartialHomeomorph C Y)
    (h₀ : (⟨(q₀.val.1,g q₀.val.2),q₀.property⟩ : C) ∈ U.source)
    (hU : EqOn U (fun q : C ↦ q.val.2) U.source) :
    ∃ V : OpenPartialHomeomorph (compactIncidenceBaseChange C g) T, q₀ ∈ V.source ∧
      EqOn V (fun q : compactIncidenceBaseChange C g ↦ q.val.2) V.source := by
  classical
  let A := compactIncidenceBaseChange C g
  let L (q : A) : C := ⟨(q.val.1,g q.val.2),q.property⟩
  let S := L ⁻¹' U.source
  let V := g ⁻¹' U.target
  have hL : Continuous L :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (hg.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hMap (q : A) (hq : q ∈ S) : q.val.2 ∈ V := by
    change g q.val.2 ∈ U.target
    have hEq : U (L q) = g q.val.2 := hU hq
    rw [← hEq]
    exact U.map_source hq
  have hBack (t : T) (ht : t ∈ V) : (U.symm (g t)).val.2 = g t :=
    (hU (U.map_target ht)).symm.trans (U.right_inv ht)
  have hInc (t : T) (ht : t ∈ V) : ((U.symm (g t)).val.1,t) ∈ A := by
    change ((U.symm (g t)).val.1,g t) ∈ C
    have hEq : (U.symm (g t)).val = ((U.symm (g t)).val.1,g t) :=
      Prod.ext rfl (hBack t ht)
    exact hEq ▸ (U.symm (g t)).property
  let inv (t : T) : A := if ht : t ∈ V then ⟨((U.symm (g t)).val.1,t),hInc t ht⟩ else q₀
  have hInvVal (t : T) (ht : t ∈ V) : (inv t).val = ((U.symm (g t)).val.1,t) := by
    simp only [inv,dite_eq_left ht]
  have hInv (t : T) (ht : t ∈ V) : L (inv t) = U.symm (g t) := by
    apply Subtype.ext
    change ((inv t).val.1,g (inv t).val.2) = _
    rw [hInvVal t ht]
    exact Prod.ext rfl (hBack t ht).symm
  let E : OpenPartialHomeomorph A T := {
    toFun := fun q ↦ q.val.2
    invFun := inv
    source := S
    target := V
    map_source' := hMap
    map_target' := fun t ht ↦ by
      change L (inv t) ∈ U.source
      rw [hInv t ht]
      exact U.map_target ht
    left_inv' := fun q hq ↦ by
      apply Subtype.ext
      rw [hInvVal q.val.2 (hMap q hq)]
      have h := U.left_inv hq
      rw [hU hq] at h
      exact Prod.ext (congrArg (fun z : C ↦ z.val.1) h) rfl
    right_inv' := fun t ht ↦ congrArg Prod.snd (hInvVal t ht)
    continuousOn_toFun := (continuous_snd.comp continuous_subtype_val).continuousOn
    continuousOn_invFun := by
      apply IsInducing.subtypeVal.continuousOn_iff.2
      have h : ContinuousOn (fun t : T ↦ U.symm (g t)) V :=
        U.continuousOn_symm.comp hg.continuousOn (fun _ ht ↦ ht)
      have hProj : Continuous (fun c : C ↦ c.val.1) := continuous_fst.comp continuous_subtype_val
      exact ((hProj.comp_continuousOn h).prodMk continuous_id.continuousOn).congr hInvVal
    open_source := U.open_source.preimage hL
    open_target := U.open_target.preimage hg }
  exact ⟨E,h₀,fun _ _ ↦ rfl⟩

end QtSelection.LR.Horn
