import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Removing finitely many codimension-two affine intersections

For an endpoint outside a deleted affine fibre, every segment from that
endpoint through the fibre forces its other endpoint onto a single proper
hyperplane. A common intermediate point off all these hyperplanes gives a
two-segment path inside the punctured convex domain.
-/

noncomputable section

open Set
open scoped Convex

namespace QtSelection.LR.Horn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dense_off_linear_level {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    (f : E →ₗ[ℝ] F) (hf : Function.Surjective f) (c : F) :
    Dense {z | f z ≠ c} := by
  have h := (dense_compl_singleton c).preimage (f.isOpenMap_of_finiteDimensional hf)
  exact h

private def detNormal (f : E →ₗ[ℝ] ℝ × ℝ) (c : ℝ × ℝ) (a : E) : E →ₗ[ℝ] ℝ :=
  ((f a).2 - c.2) • (LinearMap.fst ℝ ℝ ℝ).comp f -
    ((f a).1 - c.1) • (LinearMap.snd ℝ ℝ ℝ).comp f

private def detLevel (f : E →ₗ[ℝ] ℝ × ℝ) (c : ℝ × ℝ) (a : E) : ℝ :=
  ((f a).2 - c.2) * c.1 - ((f a).1 - c.1) * c.2

private theorem detNormal_apply (f : E →ₗ[ℝ] ℝ × ℝ) (c : ℝ × ℝ) (a z : E) :
    detNormal f c a z = ((f a).2 - c.2) * (f z).1 - ((f a).1 - c.1) * (f z).2 := by
  rfl

private theorem detNormal_surjective {f : E →ₗ[ℝ] ℝ × ℝ} (hf : Function.Surjective f)
    {c : ℝ × ℝ} {a : E} (ha : f a ≠ c) : Function.Surjective (detNormal f c a) := by
  obtain ⟨x, hx⟩ : ∃ x, detNormal f c a x ≠ 0 := by
    by_cases h : (f a).2 = c.2
    · have h' : (f a).1 ≠ c.1 := fun h' ↦ ha (Prod.ext h' h)
      obtain ⟨x, hx⟩ := hf (0, 1)
      exact ⟨x, by simp [detNormal_apply, hx, sub_ne_zero.mpr h'.symm]⟩
    · obtain ⟨x, hx⟩ := hf (1, 0)
      exact ⟨x, by simp [detNormal_apply, hx, sub_ne_zero.mpr h]⟩
  intro y
  refine ⟨(y / detNormal f c a x) • x, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]

private theorem segment_avoids_fibre {f : E →ₗ[ℝ] ℝ × ℝ} {c : ℝ × ℝ} {a z p : E}
    (ha : f a ≠ c) (hz : detNormal f c a z ≠ detLevel f c a) (hp : p ∈ [a -[ℝ] z]) :
    f p ≠ c := by
  intro hfp
  obtain ⟨s, t, _, _, hst, he⟩ := hp
  have ht : t ≠ 0 := by
    intro ht
    have hs : s = 1 := by linarith only [hst, ht]
    rw [hs, ht, one_smul, zero_smul, add_zero] at he
    exact ha (he ▸ hfp)
  have hnA : detNormal f c a a = detLevel f c a := by
    rw [detNormal_apply, detLevel]
    ring
  have hnP : detNormal f c a p = detLevel f c a := by
    rw [detNormal_apply, detLevel]
    congr
  have hm := congrArg (detNormal f c a) he
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hnA, hnP] at hm
  have hh : t * (detNormal f c a z - detLevel f c a) = 0 := by
    linear_combination hm - detLevel f c a * hst
  exact hz (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht))

omit [NormedSpace ℝ E] in
private theorem dense_iInter_finite {ι : Type*} [Finite ι] {U : ι → Set E}
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) : Dense (⋂ i, U i) := by
  rw [← sInter_range]
  exact (finite_range U).dense_sInter (forall_mem_range.mpr ho) (forall_mem_range.mpr hd)

variable [FiniteDimensional ℝ E]

/-- The complement of finitely many affine fibres of surjective linear maps
to a nontrivial finite-dimensional real space is dense. -/
theorem dense_compl_iUnion_linearFibres {ι F : Type*} [Finite ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    (f : ι → E →ₗ[ℝ] F) (c : ι → F)
    (hf : ∀ i, Function.Surjective (f i)) :
    Dense (⋃ i, {z | f i z = c i})ᶜ := by
  rw [compl_iUnion]
  exact dense_iInter_finite
    (fun i ↦ (isClosed_eq (f i).continuous_of_finiteDimensional continuous_const).isOpen_compl)
    (fun i ↦ dense_off_linear_level (f i) (hf i) (c i))

/-- Removing finitely many codimension-two affine fibres from a nonempty open
convex set leaves a path-connected set. -/
theorem isPathConnected_open_convex_diff_iUnion_codimTwoFibres {ι : Type*} [Finite ι]
    (f : ι → E →ₗ[ℝ] ℝ × ℝ) (c : ι → ℝ × ℝ)
    (hf : ∀ i, Function.Surjective (f i)) {C : Set E}
    (hOpen : IsOpen C) (hConv : Convex ℝ C) (hNe : C.Nonempty) :
    IsPathConnected (C \ ⋃ i, {z | f i z = c i}) := by
  let S : Set E := ⋃ i, {z | f i z = c i}
  obtain ⟨a, ha, haS⟩ := (dense_compl_iUnion_linearFibres f c hf).inter_open_nonempty C hOpen hNe
  refine ⟨a, ⟨ha, haS⟩, ?_⟩
  intro b hb
  have hDense (w : E) (hw : w ∉ S) : Dense (⋂ i, {z | detNormal (f i) (c i) w z ≠
      detLevel (f i) (c i) w}) := by
    refine dense_iInter_finite (fun i ↦ ?_) (fun i ↦ ?_)
    · exact (isClosed_eq (detNormal (f i) (c i) w).continuous_of_finiteDimensional
        continuous_const).isOpen_compl
    · exact dense_off_linear_level _ (detNormal_surjective (hf i) fun h ↦ hw (mem_iUnion.mpr ⟨i, h⟩)) _
  have hGOpen (w : E) : IsOpen (⋂ i, {z | detNormal (f i) (c i) w z ≠ detLevel (f i) (c i) w}) :=
    isOpen_iInter_of_finite fun i ↦
      (isClosed_eq (detNormal (f i) (c i) w).continuous_of_finiteDimensional
        continuous_const).isOpen_compl
  obtain ⟨z, hzC, hzA, hzB⟩ := ((hDense a haS).inter_of_isOpen_left (hDense b hb.2)
    (hGOpen a)).inter_open_nonempty C hOpen hNe
  have hseg (w : E) (hwC : w ∈ C) (hwS : w ∉ S)
      (hz : ∀ i, detNormal (f i) (c i) w z ≠ detLevel (f i) (c i) w) :
      [w -[ℝ] z] ⊆ C \ S := by
    intro p hp
    refine ⟨hConv.segment_subset hwC hzC hp, ?_⟩
    rintro hpS
    obtain ⟨i, hi⟩ := mem_iUnion.mp hpS
    exact segment_avoids_fibre (fun h ↦ hwS (mem_iUnion.mpr ⟨i, h⟩)) (hz i) hp hi
  exact (JoinedIn.of_segment_subset (hseg a ha haS (mem_iInter.mp hzA))).trans
    (JoinedIn.of_segment_subset (hseg b hb.1 hb.2 (mem_iInter.mp hzB))).symm

end QtSelection.LR.Horn
