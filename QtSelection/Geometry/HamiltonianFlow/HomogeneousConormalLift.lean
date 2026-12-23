import QtSelection.Geometry.HamiltonianFlow.ConormalEquation

/-!
# Homogeneous equations realizing eigenvectors of the differential
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

section Projection

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

private def spectralFactor (T : M →ₗ[K] M) (χ l : K) : M →ₗ[K] M := by
  classical
  exact if l = χ then LinearMap.id else (χ - l)⁻¹ • (T - l • LinearMap.id)

private def spectralProjector (T : M →ₗ[K] M) (χ : K) : List K → M →ₗ[K] M
  | [] => LinearMap.id
  | l :: L => (spectralFactor T χ l).comp (spectralProjector T χ L)

private theorem spectralFactor_apply_self (T : M →ₗ[K] M) (χ l : K) {x : M}
    (hx : T x = χ • x) : spectralFactor T χ l x = x := by
  by_cases h : l = χ
  · simp [spectralFactor, h]
  · simp only [spectralFactor, ite_eq_right h, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hx, ← sub_smul, smul_smul]
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), one_smul]

private theorem spectralProjector_apply_self (T : M →ₗ[K] M) (χ : K) (weights : List K) {x : M}
    (hx : T x = χ • x) : spectralProjector T χ weights x = x := by
  induction weights with
  | nil => rfl
  | cons l L ih =>
    simp only [spectralProjector, LinearMap.comp_apply, ih]
    exact spectralFactor_apply_self T χ l hx

open Classical in
private theorem spectralProjector_apply_eq_prod_smul (T : M →ₗ[K] M) (χ l : K)
    (weights : List K) {x : M} (hx : T x = l • x) :
    spectralProjector T χ weights x =
      (weights.map fun ν ↦ if ν = χ then 1 else (χ - ν)⁻¹ * (l - ν)).prod • x := by
  classical
  induction weights with
  | nil => simp [spectralProjector]
  | cons ν L ih =>
    simp only [spectralProjector, LinearMap.comp_apply, ih, map_smul, spectralFactor,
      List.map_cons, List.prod_cons]
    by_cases h : ν = χ
    · simp [h]
    · simp only [h, ite_false, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.id_apply, hx, ← sub_smul, smul_smul]
      rw [mul_comm]

private theorem spectralProjector_apply_eq_zero_of_mem (T : M →ₗ[K] M) (χ : K)
    (weights : List K) {l : K} (hl : l ∈ weights) (h : l ≠ χ) {x : M}
    (hx : T x = l • x) : spectralProjector T χ weights x = 0 := by
  classical
  rw [spectralProjector_apply_eq_prod_smul T χ l weights hx]
  have hZero : (0 : K) ∈ weights.map (fun ν ↦ if ν = χ then 1 else (χ - ν)⁻¹ * (l - ν)) :=
    List.mem_map.mpr ⟨l, hl, by simp [h]⟩
  rw [List.prod_eq_zero hZero, zero_smul]

private theorem spectralProjector_mem (T : M →ₗ[K] M) (χ : K) (weights : List K)
    (I : Submodule K M) (hT : Set.MapsTo T (I : Set M) I) {x : M} (hx : x ∈ I) :
    spectralProjector T χ weights x ∈ I := by
  induction weights with
  | nil => exact hx
  | cons l L ih =>
    simp only [spectralProjector, LinearMap.comp_apply, spectralFactor]
    split_ifs
    · exact ih
    · exact I.smul_mem _ (I.sub_mem (hT ih) (I.smul_mem _ ih))

private theorem spectralProjector_natural (T : M →ₗ[K] M) (U : N →ₗ[K] N)
    (d : M →ₗ[K] N) (hD : ∀ x, d (T x) = U (d x)) (χ : K) (weights : List K) (f : M) :
    d (spectralProjector T χ weights f) = spectralProjector U χ weights (d f) := by
  induction weights with
  | nil => rfl
  | cons l L ih =>
    simp only [spectralProjector, LinearMap.comp_apply, spectralFactor]
    split_ifs
    · simpa only [LinearMap.id_apply] using ih
    · simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
        map_sub, hD, ih]

/-- Selecting one character from a finite weight decomposition preserves a
stable linear ideal and preserves the differential when it already has that
character. A single group element separating the occurring weights suffices. -/
theorem exists_homogeneous_lift_of_finite_weight_decomposition
    {G σ : Type*} [Fintype σ] (T : G → M →ₗ[K] M) (t₀ : G) (χ : G → K)
    (I : Submodule K M) (hStable : Set.MapsTo (T t₀) (I : Set M) I)
    (d : M →ₗ[K] N) (U : N →ₗ[K] N) (hD : ∀ x, d (T t₀ x) = U (d x))
    (f : M) (hf : f ∈ I) (hDf : U (d f) = χ t₀ • d f)
    (a : σ → M) (weight : σ → G → K) (hSum : f = ∑ i, a i)
    (hWeight : ∀ i g, T g (a i) = weight i g • a i)
    (hSep : ∀ i, weight i t₀ = χ t₀ → weight i = χ) :
    ∃ f' ∈ I, d f' = d f ∧ ∀ g : G, T g f' = χ g • f' := by
  classical
  let weights := (Finset.univ.toList : List σ).map fun i ↦ weight i t₀
  let P := spectralProjector (T t₀) (χ t₀) weights
  refine ⟨P f, spectralProjector_mem _ _ _ I hStable hf, ?_, ?_⟩
  · exact (spectralProjector_natural _ U d hD _ _ f).trans
      (spectralProjector_apply_self U _ _ hDf)
  · intro g
    rw [hSum, map_sum, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : weight i t₀ = χ t₀
    · have hP : P (a i) = a i := spectralProjector_apply_self _ _ _ (h ▸ hWeight i t₀)
      rw [hP, hWeight, hSep i h]
    · have hi : weight i t₀ ∈ weights := by
        apply List.mem_map.mpr
        exact ⟨i, by simp, rfl⟩
      have hP : P (a i) = 0 := spectralProjector_apply_eq_zero_of_mem _ _ _ hi h (hWeight i t₀)
      rw [hP, map_zero, smul_zero]

end Projection

end QtSelection.Geometry.HamiltonianFlow
