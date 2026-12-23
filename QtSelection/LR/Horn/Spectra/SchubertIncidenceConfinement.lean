import QtSelection.LR.Horn.Spectra.SchubertIncidenceClosed

/-!
# Confinement near a singleton incidence

When the distinguished tuple of flags has a unique incident plane, compactness
of orthonormal frames confines the incident planes for nearby tuples to any
open neighborhood of that plane's orthogonal projection.
-/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QtSelection.LR.Horn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Passing from an orthonormal frame to the orthogonal projector onto
its span is continuous in the operator norm. -/
theorem continuous_starProjection_span_orthonormalFrame (r : ℕ) :
    Continuous fun v : OrthonormalFrame E r ↦
      (Submodule.span ℂ (Set.range v.val)).starProjection := by
  have hEq (v : OrthonormalFrame E r) :
      (Submodule.span ℂ (Set.range v.val)).starProjection =
        ∑ i, InnerProductSpace.rankOne ℂ (v.val i) (v.val i) := by
    let W := Submodule.span ℂ (Set.range v.val)
    let w (i : Fin r) : W := ⟨v.val i, Submodule.subset_span (Set.mem_range_self i)⟩
    have hw : Orthonormal ℂ w := by
      rw [orthonormal_iff_ite] at ⊢
      exact orthonormal_iff_ite.mp v.property
    have hTop : Submodule.span ℂ (Set.range w) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      exact (finrank_span_eq_card hw.linearIndependent).trans
        (finrank_span_eq_card v.property.linearIndependent).symm
    let b := OrthonormalBasis.mk hw hTop.ge
    simpa only [b, OrthonormalBasis.coe_mk] using b.starProjection_eq_sum_rankOne
  simp_rw [hEq]
  apply continuous_finsetSum
  intro i _
  have hv : Continuous (fun v : OrthonormalFrame E r ↦ v.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  change Continuous (fun v : OrthonormalFrame E r ↦
    ContinuousLinearMap.smulRightL ℂ E E (innerSL ℂ (v.val i)) (v.val i))
  exact ((ContinuousLinearMap.smulRightL ℂ E E).continuous.comp
    ((innerSL ℂ).continuous.comp hv)).clm_apply hv

/-- At a singleton incidence, all nearby incident planes have orthogonal
projection in any prescribed open neighborhood of the distinguished one. -/
theorem eventually_starProjection_mem_of_unique_incident_plane
    {X ι : Type*} [TopologicalSpace X] {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module ℂ (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, T2Space (F i)]
    (P : ∀ i, X → E →ₗ[ℂ] F i) (hP : ∀ i, Continuous (fun t : X × E ↦ P i t.1 t.2))
    (r : ℕ) (k : ι → ℕ) (x₀ : X) (W₀ : Submodule ℂ E)
    (hUnique : ∀ W : Submodule ℂ E, Module.finrank ℂ W = r →
      (∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ LinearMap.ker (P i x₀))) → W = W₀)
    (U : Set (E →L[ℂ] E)) (hU : IsOpen U) (hW₀ : W₀.starProjection ∈ U) :
    ∀ᶠ x in 𝓝 x₀, ∀ W : Submodule ℂ E, Module.finrank ℂ W = r →
      (∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ LinearMap.ker (P i x))) → W.starProjection ∈ U := by
  let C : Set X := {x | ∃ W : Submodule ℂ E, W.starProjection ∉ U ∧ Module.finrank ℂ W = r ∧
    ∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ LinearMap.ker (P i x))}
  have hClosed : IsClosed C := isClosed_exists_plane_finrank_inf_ker_with_condition P hP r k
    (fun W ↦ W.starProjection ∉ U)
    ((hU.preimage (continuous_starProjection_span_orthonormalFrame r)).isClosed_compl)
  have hx₀ : x₀ ∈ Cᶜ := by
    rintro ⟨W, hOutside, hdim, hInc⟩
    exact hOutside (hUnique W hdim hInc ▸ hW₀)
  filter_upwards [hClosed.isOpen_compl.mem_nhds hx₀] with x hx W hr hInc
  by_contra hOut
  exact hx ⟨W, hOut, hr, hInc⟩

/-- In a splitting with the unique central plane horizontal, all nearby
incident planes are graphs with slopes in any prescribed neighborhood of zero. -/
theorem eventually_graph_mem_of_unique_incident_plane
    {X ι D H : Type*} [TopologicalSpace X] {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module ℂ (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, T2Space (F i)]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    (e : E ≃L[ℂ] D × H)
    (P : ∀ i, X → E →ₗ[ℂ] F i) (hP : ∀ i, Continuous (fun t : X × E ↦ P i t.1 t.2))
    (k : ι → ℕ) (x₀ : X) (W₀ : Submodule ℂ E)
    (hHorizontal : ∀ x : D, e.symm (x, 0) ∈ W₀)
    (hUnique : ∀ W : Submodule ℂ E, Module.finrank ℂ W = Module.finrank ℂ D →
      (∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ LinearMap.ker (P i x₀))) → W = W₀)
    (N : Set (D →L[ℂ] H)) (hN : N ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 x₀, ∀ W : Submodule ℂ E, Module.finrank ℂ W = Module.finrank ℂ D →
      (∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ LinearMap.ker (P i x))) →
      ∃ y ∈ N, W.map e.toLinearEquiv.toLinearMap = (ContinuousLinearMap.toLinearMap y).graph := by
  let t : D →L[ℂ] E := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ D H)
  let A (T : E →L[ℂ] E) : D →L[ℂ] D := (ContinuousLinearMap.fst ℂ D H).comp
    (e.toContinuousLinearMap.comp (T.comp t))
  let B (T : E →L[ℂ] E) : D →L[ℂ] H := (ContinuousLinearMap.snd ℂ D H).comp
    (e.toContinuousLinearMap.comp (T.comp t))
  let slope (T : E →L[ℂ] E) : D →L[ℂ] H := (B T).comp (Ring.inverse (A T))
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hCenter (x : D) : e (W₀.starProjection (t x)) = (x, 0) := by
    change e (W₀.starProjection (e.symm (x, 0))) = _
    rw [Submodule.starProjection_eq_self_iff.mpr (hHorizontal x), e.apply_symm_apply]
  have hA₀ : A W₀.starProjection = 1 :=
    ContinuousLinearMap.ext fun x ↦ congrArg Prod.fst (hCenter x)
  have hB₀ : B W₀.starProjection = 0 :=
    ContinuousLinearMap.ext fun x ↦ congrArg Prod.snd (hCenter x)
  have hInv : ContinuousAt (fun T ↦ Ring.inverse (A T)) W₀.starProjection := by
    have hAt : ContinuousAt Ring.inverse (A W₀.starProjection) := by
      rw [hA₀]
      exact NormedRing.inverse_continuousAt (1 : (D →L[ℂ] D)ˣ)
    exact hAt.comp hA.continuousAt
  have hSlope : ContinuousAt slope W₀.starProjection := hB.continuousAt.clm_comp hInv
  have hSlope₀ : slope W₀.starProjection = 0 := by
    change (B W₀.starProjection).comp _ = 0
    rw [hB₀, ContinuousLinearMap.zero_comp]
  have hAUnit : ∀ᶠ T in 𝓝 W₀.starProjection, IsUnit (A T) :=
    hA.continuousAt.eventually (Units.isOpen.mem_nhds (hA₀ ▸ isUnit_one))
  have hSlopeIn : ∀ᶠ T in 𝓝 W₀.starProjection, slope T ∈ N :=
    hSlope.eventually (hSlope₀ ▸ hN)
  obtain ⟨U, hU, hOpen, hMem⟩ := mem_nhds_iff.mp (hAUnit.and hSlopeIn)
  filter_upwards [eventually_starProjection_mem_of_unique_incident_plane
    P hP (Module.finrank ℂ D) k x₀ W₀ hUnique U hOpen hMem] with x hx W hRank hFlags
  obtain ⟨hUnit, hSlopeW⟩ := hU (hx W hRank hFlags)
  let y := slope W.starProjection
  refine ⟨y, hSlopeW, Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ ?_)⟩
  · intro z hz
    have hz' : z.2 = y z.1 := hz
    let x' := Ring.inverse (A W.starProjection) z.1
    let w := W.starProjection (t x')
    have hw : w ∈ W := W.starProjection_apply_mem _
    have hFst : (e w).1 = z.1 := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hUnit) z.1
    have hSnd : (e w).2 = z.2 := hz'.symm
    exact ⟨w, hw, Prod.ext hFst hSnd⟩
  · rw [← (Submodule.equivMapOfInjective _ e.injective W).finrank_eq, hRank]
    rw [LinearMap.graph_eq_range_prod]
    let g : D →ₗ[ℂ] D × H := (LinearMap.id : D →ₗ[ℂ] D).prod y.toLinearMap
    have hg : Function.Injective g := fun _ _ h ↦ congrArg Prod.fst h
    exact (LinearEquiv.ofInjective g hg).finrank_eq.le

end QtSelection.LR.Horn
