import QtSelection.LR.Horn.Spectra.SchubertIncidenceClosed

/-!
# Closed incidence with a moving orthogonal projector

Adding the kernel of the identity minus the projector as one incidence
remembers the limiting plane in the compact frame argument.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Requiring the ambient operator to fix the witness plane gives a
closed relation between the parameter and the operator. -/
theorem isClosed_incidence_with_fixed_plane_operator
    {X ι : Type*} [TopologicalSpace X] {F : ι → Type u}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module ℂ (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, T2Space (F i)]
    (P : ∀ i, X → E →ₗ[ℂ] F i) (hP : ∀ i, Continuous (fun t : X × E ↦ P i t.1 t.2))
    (r : ℕ) (k : ι → ℕ) :
    IsClosed {t : X × (E →L[ℂ] E) | ∃ W : Submodule ℂ E, Module.finrank ℂ W = r ∧
      W ≤ LinearMap.ker (LinearMap.id - t.2.toLinearMap) ∧
        ∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ LinearMap.ker (P i t.1))} := by
  let Z := X × (E →L[ℂ] E)
  let H : Option ι → Type u
    | none => E
    | some i => F i
  let (i : Option ι) : AddCommMonoid (H i) := by cases i <;> infer_instance
  let (i : Option ι) : Module ℂ (H i) := by cases i <;> infer_instance
  let (i : Option ι) : TopologicalSpace (H i) := by cases i <;> infer_instance
  let (i : Option ι) : T2Space (H i) := by cases i <;> infer_instance
  let Q : ∀ i : Option ι, Z → E →ₗ[ℂ] H i
    | none, z => LinearMap.id - z.2.toLinearMap
    | some i, z => P i z.1
  let d : Option ι → ℕ := fun i ↦ i.elim r k
  have hQ (i : Option ι) : Continuous (fun z : Z × E ↦ Q i z.1 z.2) := by
    cases i with
    | none =>
      change Continuous (fun z : Z × E ↦ z.2 - z.1.2 z.2)
      exact continuous_snd.sub (continuous_fst.snd.clm_apply continuous_snd)
    | some i => exact (hP i).comp (continuous_fst.fst.prodMk continuous_snd)
  convert isClosed_exists_plane_finrank_inf_ker Q hQ r d using 1
  ext t
  constructor
  · rintro ⟨W, hr, hFix, hInc⟩
    refine ⟨W, hr, fun i ↦ ?_⟩
    cases i with
    | none =>
      change r ≤ Module.finrank ℂ ↥(W ⊓ LinearMap.ker (LinearMap.id - t.2.toLinearMap))
      rw [inf_eq_left.mpr hFix, hr]
    | some i => exact hInc i
  · rintro ⟨W, hr, hInc⟩
    have hFix : W ⊓ LinearMap.ker (LinearMap.id - t.2.toLinearMap) = W :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (hr ▸ hInc none)
    exact ⟨W, hr, inf_eq_left.mp hFix, fun i ↦ hInc (some i)⟩

/-- A limit of incident planes, expressed by convergence of their
orthogonal projectors, satisfies the limiting incidence conditions. -/
theorem incidence_of_tendsto_starProjection
    {X ι A : Type*} [TopologicalSpace X] {F : ι → Type u}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module ℂ (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, T2Space (F i)]
    (P : ∀ i, X → E →ₗ[ℂ] F i) (hP : ∀ i, Continuous (fun t : X × E ↦ P i t.1 t.2))
    (r : ℕ) (k : ι → ℕ) {f : Filter A} [f.NeBot] {x : A → X} {x₀ : X}
    {W : A → Submodule ℂ E} {W₀ : Submodule ℂ E}
    (hRank₀ : Module.finrank ℂ W₀ = r)
    (hLimit : Tendsto (fun a ↦ (x a, (W a).starProjection)) f (𝓝 (x₀, W₀.starProjection)))
    (hInc : ∀ᶠ a in f, Module.finrank ℂ (W a) = r ∧
      ∀ i, k i ≤ Module.finrank ℂ ↥(W a ⊓ LinearMap.ker (P i (x a)))) :
    ∀ i, k i ≤ Module.finrank ℂ ↥(W₀ ⊓ LinearMap.ker (P i x₀)) := by
  have hClosed := isClosed_incidence_with_fixed_plane_operator P hP r k
  have hMem : ∀ᶠ a in f, (x a, (W a).starProjection) ∈
      {t : X × (E →L[ℂ] E) | ∃ U : Submodule ℂ E, Module.finrank ℂ U = r ∧
        U ≤ LinearMap.ker (LinearMap.id - t.2.toLinearMap) ∧
          ∀ i, k i ≤ Module.finrank ℂ ↥(U ⊓ LinearMap.ker (P i t.1))} := by
    filter_upwards [hInc] with a ha
    refine ⟨W a, ha.1, fun v hv ↦ ?_, ha.2⟩
    change v - (W a).starProjection v = 0
    rw [Submodule.starProjection_eq_self_iff.mpr hv, sub_self]
  obtain ⟨U, hU, hFix, hBounds⟩ := hClosed.mem_of_tendsto hLimit hMem
  have hLe : U ≤ W₀ := by
    intro v hv
    have hvFix : v - W₀.starProjection v = 0 := hFix hv
    exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hvFix).symm
  have he : U = W₀ := Submodule.eq_of_le_of_finrank_eq hLe (hU.trans hRank₀.symm)
  exact he ▸ hBounds

end QtSelection.LR.Horn
