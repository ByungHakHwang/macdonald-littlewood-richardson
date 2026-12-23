import QtSelection.LR.Horn.Spectra.SchubertCoordinateIncidence

/-!
# Local incidence in affine matrix coordinates

An arbitrary basis identifies the three inverse-frame operators with
three complex matrices. The local incidence property then holds on a
nonempty open set in the affine space of these matrix entries.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- Read the matrix of one flag from the affine coordinates of three flags. -/
def schubertFrameMatrix (x : (Fin 3 × Fin n × Fin n) → ℂ) (j : Fin 3) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦ x (j, a, b)

private def frameMatrixLinear (j : Fin 3) :
    ((Fin 3 × Fin n × Fin n) → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun x := schubertFrameMatrix x j
  map_add' x y := by ext a b; rfl
  map_smul' a x := by ext i j; rfl

private def frameMatrixOperator (j : Fin 3) :
    ((Fin 3 × Fin n × Fin n) → ℂ) →ₗ[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.toLin'.toLinearMap.comp (frameMatrixLinear j))

private theorem frameMatrixOperator_toLinearMap (x : (Fin 3 × Fin n × Fin n) → ℂ) (j : Fin 3) :
    (frameMatrixOperator j x).toLinearMap = (schubertFrameMatrix x j).mulVecLin := by
  change Matrix.toLin' (schubertFrameMatrix x j) = _
  exact Matrix.toLin'_apply' _

private theorem coordinateFlagIncidence_of_precompose
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    (r : ℕ) (S : Fin 3 → ι → Finset (Fin n)) (k : Fin 3 → ι → ℕ)
    (e : V ≃ₗ[ℂ] (Fin n → ℂ))
    (T : Fin 3 → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (h : CoordinateFlagIncidence r S k (fun j ↦ (T j).comp e.toLinearMap)) :
    CoordinateFlagIncidence r S k T := by
  obtain ⟨W, hW, hInc⟩ := h
  refine ⟨W.map e.toLinearMap, ((Submodule.equivMapOfInjective e.toLinearMap
    e.injective W).finrank_eq).symm.trans hW, ?_⟩
  intro j i
  have hd := hInc j i
  rw [Submodule.comap_comp] at hd
  rw [Submodule.map_inf_eq_map_inf_comap,
    ← (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq]
  exact hd

/-- A property holding near the inverse frames transfers to a
neighborhood of the corresponding arrays of matrix entries. -/
theorem exists_eventually_matrixCoordinateFrames_of_eventually
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Q : (Fin 3 → V →ₗ[ℂ] (Fin n → ℂ)) → Prop)
    (b : V ≃L[ℂ] (Fin n → ℂ)) (e : Fin 3 → V ≃L[ℂ] (Fin n → ℂ))
    (h : ∀ᶠ T : Fin 3 → V →L[ℂ] (Fin n → ℂ) in 𝓝 (fun j ↦ (e j).toContinuousLinearMap),
      Q (fun j ↦ (T j).toLinearMap)) :
    ∃ x₀ : (Fin 3 × Fin n × Fin n) → ℂ, ∀ᶠ x in 𝓝 x₀,
      Q (fun j ↦ (schubertFrameMatrix x j).mulVecLin.comp b.toLinearEquiv.toLinearMap) := by
  let x₀ : (Fin 3 × Fin n × Fin n) → ℂ := fun a ↦
    Matrix.toLin'.symm (((e a.1).toContinuousLinearMap.comp b.symm.toContinuousLinearMap).toLinearMap)
      a.2.1 a.2.2
  let T (x : (Fin 3 × Fin n × Fin n) → ℂ) (j : Fin 3) :=
    (frameMatrixOperator j x).comp b.toContinuousLinearMap
  have hT : Continuous T := continuous_pi fun j ↦
    (frameMatrixOperator j).continuous_of_finiteDimensional.clm_comp continuous_const
  have h₀ : T x₀ = fun j ↦ (e j).toContinuousLinearMap := by
    funext j
    have hOne : frameMatrixOperator j x₀ =
        (e j).toContinuousLinearMap.comp b.symm.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro v
      change Matrix.toLin' (schubertFrameMatrix x₀ j) v = _
      have hm : schubertFrameMatrix x₀ j =
          Matrix.toLin'.symm (((e j).toContinuousLinearMap.comp b.symm.toContinuousLinearMap).toLinearMap) := by
        ext a c
        rfl
      rw [hm, LinearEquiv.apply_symm_apply]
      rfl
    change (frameMatrixOperator j x₀).comp b.toContinuousLinearMap = _
    rw [hOne]
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (e j) (b.symm_apply_apply v)
  have hNe : Tendsto T (𝓝 x₀) (𝓝 (fun j ↦ (e j).toContinuousLinearMap)) :=
    h₀ ▸ hT.continuousAt.tendsto
  refine ⟨x₀, ?_⟩
  filter_upwards [hNe.eventually h] with x hx
  change Q (fun j ↦ (T x j).toLinearMap) at hx
  have hEq : (fun j ↦ (T x j).toLinearMap) =
      (fun j ↦ (schubertFrameMatrix x j).mulVecLin.comp b.toLinearEquiv.toLinearMap) := by
    funext j
    change ((frameMatrixOperator j x).comp b.toContinuousLinearMap).toLinearMap = _
    rw [ContinuousLinearMap.toLinearMap_comp, frameMatrixOperator_toLinearMap]
    exact LinearMap.ext fun _ ↦ rfl
  exact hEq ▸ hx

/-- An ordinary neighborhood of inverse frames transfers to a nonempty
ordinary open subset of the three matrix coordinate arrays. -/
theorem exists_open_matrixCoordinateFlagIncidence_of_eventually
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*}
    (r : ℕ) (S : Fin 3 → ι → Finset (Fin n)) (k : Fin 3 → ι → ℕ)
    (b : V ≃L[ℂ] (Fin n → ℂ)) (e : Fin 3 → V ≃L[ℂ] (Fin n → ℂ))
    (h : ∀ᶠ T : Fin 3 → V →L[ℂ] (Fin n → ℂ) in 𝓝 (fun j ↦ (e j).toContinuousLinearMap),
      CoordinateFlagIncidence r S k (fun j ↦ (T j).toLinearMap)) :
    ∃ U : Set ((Fin 3 × Fin n × Fin n) → ℂ), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, CoordinateFlagIncidence r S k (fun j ↦ (schubertFrameMatrix x j).mulVecLin) := by
  obtain ⟨x₀, hx₀⟩ := exists_eventually_matrixCoordinateFrames_of_eventually
    (CoordinateFlagIncidence r S k) b e h
  have hMatrix : ∀ᶠ x in 𝓝 x₀,
      CoordinateFlagIncidence r S k (fun j ↦ (schubertFrameMatrix x j).mulVecLin) := by
    exact hx₀.mono fun x ↦ coordinateFlagIncidence_of_precompose r S k b.toLinearEquiv
      (fun j ↦ (schubertFrameMatrix x j).mulVecLin)
  obtain ⟨U, hSub, hOpen, hCenter⟩ := mem_nhds_iff.mp hMatrix
  exact ⟨U, hOpen, ⟨x₀, hCenter⟩, fun x hx ↦ hSub hx⟩

end QtSelection.LR.Horn
