import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Local inverse for transverse sections

A regular family restricted to a zero coordinate section remains
regular when the section is deformed by an equation with invertible
derivative in the additional coordinates.
-/

noncomputable section

open Filter Set Topology

namespace QtSelection.LR.Horn

variable {k E F T A B : Type*}

private abbrev Input (E A T : Type*) := (E × A) × T
private abbrev Output (F B T : Type*) := (F × B) × T

/-- Record both vector equations while retaining the external parameter. -/
def vectorTransverseSectionMap (G : Input E A T → F) (H : Input E A T → B) : Input E A T → Output F B T :=
  fun z ↦ ((G z, H z), z.2)

/-- Record both equations while retaining the external parameter in the scalar case. -/
abbrev transverseSectionMap (G : Input E k T → F) (H : Input E k T → k) : Input E k T → Output F k T :=
  vectorTransverseSectionMap G H

section Normed

variable [NontriviallyNormedField k] [CompleteSpace k]
  [NormedAddCommGroup E] [NormedSpace k E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace k F] [CompleteSpace F]
  [NormedAddCommGroup T] [NormedSpace k T] [CompleteSpace T]
  [NormedAddCommGroup A] [NormedSpace k A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace k B] [CompleteSpace B]

omit [CompleteSpace k] in
/-- The combined derivative is invertible when the two diagonal blocks
are invertible and the second equation has zero derivative on the first
coordinate section. -/
theorem exists_invertible_strictFDerivAt_vectorTransverseSectionMap
    (G : Input E A T → F) (H : Input E A T → B) (x : E) (t₀ : T)
    (DG : Input E A T →L[k] F) (DH : Input E A T →L[k] B)
    (hG : HasStrictFDerivAt G DG ((x, 0), t₀)) (hH : HasStrictFDerivAt H DH ((x, 0), t₀))
    (D : E ≃L[k] F) (hG0 : HasStrictFDerivAt (fun y ↦ G ((y, 0), t₀)) (D : E →L[k] F) x)
    (C : A ≃L[k] B)
    (hH0 : HasStrictFDerivAt (fun y ↦ H ((y, 0), t₀)) (0 : E →L[k] B) x)
    (hHx : HasStrictFDerivAt (fun s ↦ H ((x, s), t₀)) (C : A →L[k] B) 0) :
    ∃ J : Input E A T ≃L[k] Output F B T,
      HasStrictFDerivAt (vectorTransverseSectionMap G H) (J : Input E A T →L[k] Output F B T) ((x,0),t₀) := by
  let L := ContinuousLinearMap.inl k E A
  let R := ContinuousLinearMap.inr k E A
  let LE : E →L[k] Input E A T := L.prod 0
  let RK : A →L[k] Input E A T := R.prod 0
  have hLinearLeft : HasStrictFDerivAt (fun y : E ↦ ((y, 0), t₀)) LE x :=
    L.hasStrictFDerivAt.prodMk (hasStrictFDerivAt_const t₀ x)
  have hLinearRight : HasStrictFDerivAt (fun s : A ↦ ((x, s), t₀)) RK 0 :=
    (((hasStrictFDerivAt_const x (0 : A)).prodMk (hasStrictFDerivAt_id (𝕜 := k) (0 : A))).prodMk
      (hasStrictFDerivAt_const t₀ (0 : A)))
  have hDG : DG.comp LE = (D : E →L[k] F) := by
    have h := hG.hasFDerivAt.comp x hLinearLeft.hasFDerivAt
    exact h.unique hG0.hasFDerivAt
  have hGsplit (y : E) (s : A) (t : T) : DG ((y,s),t) = D y + DG ((0,s),t) := by
    calc
      DG ((y,s),t) = DG (LE y + ((0,s),t)) := congrArg DG (by simp [LE, L])
      _ = D y + DG ((0,s),t) := by
        rw [map_add, show DG (LE y) = D y from DFunLike.congr_fun hDG y]
  have hZero : DH.comp LE = 0 := (hH.comp x hLinearLeft).hasFDerivAt.unique hH0.hasFDerivAt
  have hAdditional : DH.comp RK = (C : A →L[k] B) :=
    (hH.comp 0 hLinearRight).hasFDerivAt.unique hHx.hasFDerivAt
  have hHsplit (y : E) (s : A) (t : T) : DH ((y,s),t) = C s + DH ((0, 0),t) := by
    calc
      DH ((y,s),t) = DH (LE y + RK s + ((0,0),t)) := congrArg DH (by simp [LE, RK, L, R])
      _ = C s + DH ((0,0),t) := by
        rw [map_add, map_add,
          show DH (LE y) = 0 from DFunLike.congr_fun hZero y,
          show DH (RK s) = C s from DFunLike.congr_fun hAdditional s, zero_add]
  let L' : Input E A T →L[k] Output F B T :=
    (DG.prod DH).prod (ContinuousLinearMap.snd k (E × A) T)
  have hA (y : E) (s : A) (t : T) :
      L' ((y,s),t) = ((D y + DG ((0,s),t), C s + DH ((0,0),t)), t) :=
    Prod.ext (Prod.ext (hGsplit y s t) (hHsplit y s t)) rfl
  have hInj : Function.Injective L' := by
    rintro ⟨⟨y,s⟩,t⟩ ⟨⟨y',s'⟩,t'⟩ he
    rw [hA, hA, Prod.mk.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨hey, hes⟩, rfl⟩ := he
    have hs : s = s' := C.injective (add_right_cancel hes)
    subst s'
    have hy : y = y' := D.injective (add_right_cancel hey)
    exact hy ▸ rfl
  have hSurj : Function.Surjective L' := by
    rintro ⟨⟨v,b⟩,t⟩
    let s := C.symm (b - DH ((0,0),t))
    let y := D.symm (v - DG ((0,s),t))
    refine ⟨((y,s),t), ?_⟩
    rw [hA]
    have hy : D y + DG ((0,s),t) = v := by simp [y]
    have hs : C s + DH ((0,0),t) = b := by simp [s]
    rw [hy, hs]
  refine ⟨ContinuousLinearEquiv.ofBijective L' (LinearMap.ker_eq_bot.mpr hInj) (LinearMap.range_eq_top.mpr hSurj), ?_⟩
  rw [ContinuousLinearEquiv.coe_ofBijective]
  exact (hG.prodMk hH).prodMk (ContinuousLinearMap.snd k (E × A) T).hasStrictFDerivAt

omit [CompleteSpace k] in
/-- The vector section map is locally invertible at a transverse central point. -/
theorem exists_openPartialHomeomorph_vectorTransverseSectionMap
    (G : Input E A T → F) (H : Input E A T → B) (x : E) (t₀ : T)
    (DG : Input E A T →L[k] F) (DH : Input E A T →L[k] B)
    (hG : HasStrictFDerivAt G DG ((x, 0), t₀)) (hH : HasStrictFDerivAt H DH ((x, 0), t₀))
    (D : E ≃L[k] F) (hG0 : HasStrictFDerivAt (fun y ↦ G ((y, 0), t₀)) (D : E →L[k] F) x)
    (C : A ≃L[k] B)
    (hH0 : HasStrictFDerivAt (fun y ↦ H ((y, 0), t₀)) (0 : E →L[k] B) x)
    (hHx : HasStrictFDerivAt (fun s ↦ H ((x, s), t₀)) (C : A →L[k] B) 0) :
    ∃ U : OpenPartialHomeomorph (Input E A T) (Output F B T), ((x, 0), t₀) ∈ U.source ∧
      (U : Input E A T → Output F B T) = vectorTransverseSectionMap G H := by
  obtain ⟨J, hJ⟩ := exists_invertible_strictFDerivAt_vectorTransverseSectionMap G H x t₀ DG DH hG hH D hG0 C hH0 hHx
  exact ⟨hJ.toOpenPartialHomeomorph _, hJ.mem_toOpenPartialHomeomorph_source, hJ.toOpenPartialHomeomorph_coe⟩

/-- A nonzero scalar slope gives the local inverse in the one-box case. -/
theorem exists_openPartialHomeomorph_transverseSectionMap
    (G : Input E k T → F) (H : Input E k T → k) (x : E) (t₀ : T)
    (DG : Input E k T →L[k] F) (DH : Input E k T →L[k] k)
    (hG : HasStrictFDerivAt G DG ((x, 0), t₀)) (hH : HasStrictFDerivAt H DH ((x, 0), t₀))
    (D : E ≃L[k] F) (hG0 : HasStrictFDerivAt (fun y ↦ G ((y, 0), t₀)) (D : E →L[k] F) x)
    (c : k) (hc : c ≠ 0)
    (hH0 : ∀ᶠ y in 𝓝 x, H ((y, 0), t₀) = 0)
    (hHx : ∀ᶠ s in 𝓝 (0 : k), H ((x, s), t₀) = c * s) :
    ∃ U : OpenPartialHomeomorph (Input E k T) (Output F k T), ((x, 0), t₀) ∈ U.source ∧
      (U : Input E k T → Output F k T) = transverseSectionMap G H := by
  let C := ContinuousLinearEquiv.unitsEquivAut k (Units.mk0 c hc)
  have hConst : HasStrictFDerivAt (fun y : E ↦ H ((y, 0), t₀)) (0 : E →L[k] k) x :=
    (hasStrictFDerivAt_const (𝕜 := k) (0 : k) x).congr_of_eventuallyEq (hH0.mono (fun _ hEq ↦ hEq.symm))
  have hLin : HasStrictFDerivAt (fun s ↦ H ((x,s),t₀)) (C : k →L[k] k) (0 : k) := by
    apply C.toContinuousLinearMap.hasStrictFDerivAt.congr_of_eventuallyEq
    filter_upwards [hHx] with s hs
    rw [hs]
    exact mul_comm s c
  exact exists_openPartialHomeomorph_vectorTransverseSectionMap G H x t₀ DG DH hG hH D hG0 C hConst hLin

end Normed

/-- The incidence where the frame data and vector equation are prescribed. -/
def vectorTransverseSectionSet [Zero B] (G : Input E A T → F) (H : Input E A T → B) (v : F) : Set (Input E A T) :=
  {z | G z = v ∧ H z = 0}

/-- The incidence where the frame data and scalar equation are prescribed. -/
abbrev transverseSectionSet [Zero k] (G : Input E k T → F) (H : Input E k T → k) (v : F) : Set (Input E k T) :=
  vectorTransverseSectionSet G H v

section Topological

variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace T]
  [TopologicalSpace A] [TopologicalSpace B] [Zero B]

/-- A local inverse for the combined equation map restricts to a local
inverse of the projection on the zero section with fixed frame data. -/
theorem exists_openPartialHomeomorph_vectorTransverseSection
    (G : Input E A T → F) (H : Input E A T → B) (v : F) (z₀ : vectorTransverseSectionSet G H v)
    (U : OpenPartialHomeomorph (Input E A T) (Output F B T))
    (hSource : z₀.val ∈ U.source) (hU : (U : Input E A T → Output F B T) = vectorTransverseSectionMap G H) :
    ∃ V : OpenPartialHomeomorph (vectorTransverseSectionSet G H v) T,
      z₀ ∈ V.source ∧ (V : vectorTransverseSectionSet G H v → T) = (fun w ↦ w.val.2) := by
  classical
  let X := vectorTransverseSectionSet G H v
  let slice (t : T) : Output F B T := ((v,0),t)
  let S : Set X := Subtype.val ⁻¹' U.source
  let D := slice ⁻¹' U.target
  have hSlice : Continuous slice := continuous_const.prodMk continuous_id
  have hApply (z : X) : U z.val = slice z.val.2 := by
    rw [hU]
    exact Prod.ext (Prod.ext z.property.1 z.property.2) rfl
  have hTo (z : X) (hz : z ∈ S) : z.val.2 ∈ D := by
    change slice z.val.2 ∈ U.target
    rw [← hApply z]
    exact U.map_source hz
  have hBack (t : T) (ht : t ∈ D) : U.symm (slice t) ∈ X := by
    have h := U.right_inv ht
    rw [hU] at h
    exact ⟨congrArg (fun a : Output F B T ↦ a.1.1) h, congrArg (fun a : Output F B T ↦ a.1.2) h⟩
  let inv (t : T) : X := if ht : t ∈ D then ⟨U.symm (slice t), hBack t ht⟩ else z₀
  have hInvVal (t : T) (ht : t ∈ D) : (inv t).val = U.symm (slice t) := by
    simp only [inv, dite_eq_left ht]
  let V : OpenPartialHomeomorph X T := {
    toFun := fun z ↦ z.val.2
    invFun := inv
    source := S
    target := D
    map_source' := hTo
    map_target' := fun t ht ↦ by
      change (inv t).val ∈ U.source
      rw [hInvVal t ht]
      exact U.map_target ht
    left_inv' := fun z hz ↦ by
      apply Subtype.ext
      have ht : z.val.2 ∈ D := hTo z hz
      rw [hInvVal _ ht, ← hApply z]
      exact U.left_inv hz
    right_inv' := fun t ht ↦ by
      have h := U.right_inv ht
      rw [hU] at h
      change (inv t).val.2 = t
      rw [hInvVal t ht]
      exact congrArg (fun a : Output F B T ↦ a.2) h
    continuousOn_toFun := (continuous_snd.comp continuous_subtype_val).continuousOn
    continuousOn_invFun := by
      apply IsInducing.subtypeVal.continuousOn_iff.2
      exact (U.continuousOn_symm.comp hSlice.continuousOn (fun _ ht ↦ ht)).congr hInvVal
    open_source := U.open_source.preimage continuous_subtype_val
    open_target := U.open_target.preimage hSlice }
  exact ⟨V, hSource, rfl⟩

/-- Restrict a local inverse of the combined scalar map to its zero section. -/
theorem exists_openPartialHomeomorph_transverseSection [TopologicalSpace k] [Zero k]
    (G : Input E k T → F) (H : Input E k T → k) (v : F) (z₀ : transverseSectionSet G H v)
    (U : OpenPartialHomeomorph (Input E k T) (Output F k T))
    (hSource : z₀.val ∈ U.source) (hU : (U : Input E k T → Output F k T) = transverseSectionMap G H) :
    ∃ V : OpenPartialHomeomorph (transverseSectionSet G H v) T,
      z₀ ∈ V.source ∧ (V : transverseSectionSet G H v → T) = (fun w ↦ w.val.2) :=
  exists_openPartialHomeomorph_vectorTransverseSection G H v z₀ U hSource hU

end Topological

end QtSelection.LR.Horn
