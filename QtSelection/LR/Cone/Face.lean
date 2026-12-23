import QtSelection.LR.Cone

/-!
# The minimal face cut out by active inequalities

In a finite polyhedral cone, the minimal face at a feasible point is
obtained by turning its tight inequalities into equalities. Its span is the
same subspace as the two-sided directions of the cone at that point.
-/

namespace QtSelection.LR.Cone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A convex face of a convex set has the endpoint property for each nontrivial convex
combination of two points of the set. -/
def IsConvexFaceOf (S C : Set E) : Prop :=
  S ⊆ C ∧ Convex ℝ S ∧
    ∀ p ∈ C, ∀ q ∈ C, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a • p + b • q ∈ S → p ∈ S ∧ q ∈ S

/-- The points of the cone at which every inequality tight at the base point is still tight. -/
def activeFace {ι : Type*} (A : ι → E →ₗ[ℝ] ℝ) (x : E) : Set E :=
  halfspaceCone A ∩ (activeKernel A x : Set E)

theorem self_mem_activeFace {ι : Type*} (A : ι → E →ₗ[ℝ] ℝ) {x : E}
    (hx : x ∈ halfspaceCone A) : x ∈ activeFace A x :=
  ⟨hx, fun _ hi => hi⟩

theorem isConvexFaceOf_activeFace {ι : Type*} (A : ι → E →ₗ[ℝ] ℝ) (x : E) :
    IsConvexFaceOf (activeFace A x) (halfspaceCone A) := by
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    exact ⟨convex_halfspaceCone A hp.1 hq.1 ha hb hab,
      (activeKernel A x).add_mem ((activeKernel A x).smul_mem a hp.2)
        ((activeKernel A x).smul_mem b hq.2)⟩
  · intro p hp q hq a b ha hb _ hz
    have hz' : ∀ i, A i x = 0 → a * A i p + b * A i q = 0 := by
      intro i hi
      have h := hz.2 i hi
      simpa only [map_add, map_smul, smul_eq_mul] using h
    refine ⟨⟨hp, ?_⟩, ⟨hq, ?_⟩⟩
    · intro i hi
      have hle : a * A i p ≤ 0 := by linarith [hz' i hi, mul_nonneg hb.le (hq i)]
      exact le_antisymm (nonpos_of_mul_nonpos_right hle ha) (hp i)
    · intro i hi
      have hle : b * A i q ≤ 0 := by linarith [hz' i hi, mul_nonneg ha.le (hp i)]
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hb) (hq i)

private theorem exists_convex_combination_of_backward_step (x y : E) {t : ℝ} (ht : 0 < t) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • y + b • (x - t • (y - x)) = x := by
  let a := t / (1 + t)
  let b := 1 / (1 + t)
  have hd : 0 < 1 + t := by linarith
  have ha : 0 < a := div_pos ht hd
  have hb : 0 < b := div_pos zero_lt_one hd
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, add_comm t 1, div_self hd.ne']
  have hbt : b * t = a := by
    dsimp only [a, b]
    rw [div_mul_eq_mul_div, one_mul]
  have heq : a • y + b • (x - t • (y - x)) = x := by
    rw [smul_sub, smul_smul, hbt, smul_sub]
    calc
      _ = a • x + b • x := by abel
      _ = x := by rw [← add_smul, hab, one_smul]
  exact ⟨a, b, ha, hb, hab, heq⟩

/-- The active face is contained in every face containing the base point. -/
theorem activeFace_subset_of_mem_face {ι : Type*} [Finite ι] (A : ι → E →ₗ[ℝ] ℝ)
    {x : E} {S : Set E} (hS : IsConvexFaceOf S (halfspaceCone A)) (hx : x ∈ S) :
    activeFace A x ⊆ S := by
  intro y hy
  have hxC := hS.1 hx
  have hxA := (self_mem_activeFace A hxC).2
  have hD : y - x ∈ twoSidedDirections (halfspaceCone A) x := by
    rw [twoSidedDirections_halfspaceCone A hxC]
    exact (activeKernel A x).sub_mem hy.2 hxA
  obtain ⟨t, ht, _, hm⟩ := hD
  obtain ⟨a, b, ha, hb, hab, heq⟩ := exists_convex_combination_of_backward_step x y ht
  exact (hS.2.2 y hy.1 (x - t • (y - x)) hm a b ha hb hab (heq.symm ▸ hx)).1

/-- The linear span of the minimal face equals the active-constraint subspace. -/
theorem span_activeFace_eq_activeKernel {ι : Type*} [Finite ι] (A : ι → E →ₗ[ℝ] ℝ)
    {x : E} (hx : x ∈ halfspaceCone A) :
    Submodule.span ℝ (activeFace A x) = activeKernel A x := by
  apply le_antisymm (Submodule.span_le.mpr fun _ h => h.2)
  intro v hv
  have hD : v ∈ twoSidedDirections (halfspaceCone A) x := by
    rw [twoSidedDirections_halfspaceCone A hx]
    exact hv
  obtain ⟨t, ht, hp, _⟩ := hD
  have hxF := self_mem_activeFace A hx
  have hpF : x + t • v ∈ activeFace A x :=
    ⟨hp, (activeKernel A x).add_mem hxF.2 ((activeKernel A x).smul_mem t hv)⟩
  have hd : t • v ∈ Submodule.span ℝ (activeFace A x) := by
    have hsub := (Submodule.span ℝ (activeFace A x)).sub_mem (Submodule.subset_span hpF)
      (Submodule.subset_span hxF)
    rwa [add_sub_cancel_left] at hsub
  have hs := (Submodule.span ℝ (activeFace A x)).smul_mem t⁻¹ hd
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hs

section Projection

variable {F : Type*} [AddCommGroup F] [Module ℝ F]
variable {ι : Type*} [Finite ι] (A : ι → E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] F)

/-- Over the image of the active face, every feasible lift belongs to the active face. -/
theorem mem_activeFace_of_mem_image_of_unique_fibre {x y : E} (hx : x ∈ halfspaceCone A)
    (hu : ∀ z ∈ halfspaceCone A, L z = L x → z = x)
    (hy : y ∈ halfspaceCone A) (himage : L y ∈ L '' activeFace A x) :
    y ∈ activeFace A x := by
  obtain ⟨z, hz, hzL⟩ := himage
  have hxF := self_mem_activeFace A hx
  have hD : z - x ∈ twoSidedDirections (halfspaceCone A) x := by
    rw [twoSidedDirections_halfspaceCone A hx]
    exact (activeKernel A x).sub_mem hz.2 hxF.2
  obtain ⟨t, ht, _, hw⟩ := hD
  let w := x - t • (z - x)
  obtain ⟨a, b, ha, hb, hab, heq⟩ := exists_convex_combination_of_backward_step x z ht
  have heq' : a • y + b • w = x := by
    refine hu _ (convex_halfspaceCone A hy hw ha.le hb.le hab) ?_
    have hm := congrArg L heq
    change L (a • z + b • w) = L x at hm
    rw [map_add, map_smul, map_smul, hzL] at hm
    rwa [map_add, map_smul, map_smul]
  exact ((isConvexFaceOf_activeFace A x).2.2 y hy w hw a b ha hb hab (heq'.symm ▸ hxF)).1

/-- At a unique fibre, the projection of the active face is a face of the projected cone. -/
theorem isConvexFaceOf_image_activeFace {x : E} (hx : x ∈ halfspaceCone A)
    (hu : ∀ z ∈ halfspaceCone A, L z = L x → z = x) :
    IsConvexFaceOf (L '' activeFace A x) (L '' halfspaceCone A) := by
  have hF := isConvexFaceOf_activeFace A x
  refine ⟨Set.image_mono hF.1, hF.2.1.linear_image L, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab hpoint
  have hmem := convex_halfspaceCone A hp hq ha.le hb.le hab
  have hpoint' : L (a • p + b • q) ∈ L '' activeFace A x := by
    simpa only [map_add, map_smul] using hpoint
  have hinside := mem_activeFace_of_mem_image_of_unique_fibre A L hx hu hmem hpoint'
  obtain ⟨hp', hq'⟩ := hF.2.2 p hp q hq a b ha hb hab hinside
  exact ⟨⟨p, hp', rfl⟩, ⟨q, hq', rfl⟩⟩

/-- The projection of the active face lies in every face containing the projected point. -/
theorem image_activeFace_subset_of_mem_face {x : E} (hx : x ∈ halfspaceCone A)
    {S : Set F} (hS : IsConvexFaceOf S (L '' halfspaceCone A)) (hxS : L x ∈ S) :
    L '' activeFace A x ⊆ S := by
  let S' : Set E := halfspaceCone A ∩ L ⁻¹' S
  have hS' : IsConvexFaceOf S' (halfspaceCone A) := by
    refine ⟨fun _ h => h.1, (convex_halfspaceCone A).inter (hS.2.1.linear_preimage L), ?_⟩
    intro p hp q hq a b ha hb hab hpoint
    have hcomb : a • L p + b • L q ∈ S := by
      have h := hpoint.2
      change L (a • p + b • q) ∈ S at h
      simpa only [map_add, map_smul] using h
    obtain ⟨hp', hq'⟩ := hS.2.2 (L p) ⟨p, hp, rfl⟩ (L q) ⟨q, hq, rfl⟩
      a b ha hb hab hcomb
    exact ⟨⟨hp, hp'⟩, ⟨hq, hq'⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (activeFace_subset_of_mem_face A hS' ⟨hx, hxS⟩ hy).2

/-- The two minimal faces identified by unique-fibre projection have equal span dimensions. -/
theorem finrank_span_image_activeFace {x : E} (hx : x ∈ halfspaceCone A)
    (hu : ∀ z ∈ halfspaceCone A, L z = L x → z = x) :
    Module.finrank ℝ (Submodule.span ℝ (L '' activeFace A x)) =
      Module.finrank ℝ (Submodule.span ℝ (activeFace A x)) := by
  rw [← Submodule.map_span L, span_activeFace_eq_activeKernel A hx]
  exact (activeKernelProjectionEquiv A hx L hu).finrank_eq.symm

end Projection

end QtSelection.LR.Cone
