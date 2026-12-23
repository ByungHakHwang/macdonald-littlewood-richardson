import QtSelection.LR.Horn.Spectra.SchubertTrace

/-!
# Closed incidence for moving Schubert flags

A plane and the subspaces certifying its incidence inequalities can be
represented by orthonormal frames. Compactness of these frames makes the
existence of a common plane a closed condition on the moving flags.
-/

noncomputable section

open scoped InnerProductSpace

namespace QtSelection.LR.Horn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Orthonormal families of a fixed length, with their subspace topology. -/
abbrev OrthonormalFrame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℕ) := {v : Fin r → E // Orthonormal ℂ v}

/-- Orthonormal frames of fixed length form a compact space. -/
theorem compactSpace_orthonormalFrame (r : ℕ) : CompactSpace (OrthonormalFrame E r) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hClosed : IsClosed {v : Fin r → E | Orthonormal ℂ v} := by
    have he : {v : Fin r → E | Orthonormal ℂ v} =
        ⋂ i : Fin r, ⋂ j : Fin r, {v | ⟪v i, v j⟫_ℂ = if i = j then 1 else 0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, orthonormal_iff_ite]
    rw [he]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_univ_pi fun _ : Fin r ↦ isCompact_closedBall (0 : E) 1).of_isClosed_subset
    hClosed ?_
  intro v hv i _
  rw [Metric.mem_closedBall, dist_zero_right, (show Orthonormal ℂ v from hv).norm_eq_one i]

private def frameProjection {r : ℕ} (v : Fin r → E) (x : E) : E :=
  ∑ i, ⟪v i, x⟫_ℂ • v i

omit [FiniteDimensional ℂ E] in
private theorem frameProjection_eq_self_iff {r : ℕ} {v : Fin r → E} (hv : Orthonormal ℂ v)
    (x : E) :
    frameProjection v x = x ↔ x ∈ Submodule.span ℂ (Set.range v) := by
  constructor
  · intro h
    rw [← h]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      simp [frameProjection, orthonormal_iff_ite.mp hv, ite_smul]
    | zero => simp [frameProjection]
    | add x y _ _ hx hy =>
      simp only [frameProjection, inner_add_right, add_smul, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]
    | smul a x _ hx =>
      simp only [frameProjection, inner_smul_right, mul_smul, ← Finset.smul_sum] at hx ⊢
      rw [hx]

omit [FiniteDimensional ℂ E] in
private theorem continuous_frameProjection {r : ℕ} {X : Type*} [TopologicalSpace X]
    {v : X → Fin r → E} {x : X → E} (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun t ↦ frameProjection (v t) (x t)) := by
  unfold frameProjection
  exact continuous_finsetSum _ fun i _ ↦
    (((continuous_apply i).comp hv).inner hx).smul ((continuous_apply i).comp hv)

/-- Incidence with moving kernels remains closed with an additional condition
on the witness plane whose pullback to orthonormal frames is closed. -/
theorem isClosed_exists_plane_finrank_inf_ker_with_condition
    {X ι : Type*} [TopologicalSpace X] {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module ℂ (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, T2Space (F i)]
    (P : ∀ i, X → E →ₗ[ℂ] F i) (hP : ∀ i, Continuous (fun t : X × E ↦ P i t.1 t.2))
    (r : ℕ) (k : ι → ℕ) (Q : Submodule ℂ E → Prop)
    (hQ : IsClosed {v : OrthonormalFrame E r | Q (Submodule.span ℂ (Set.range v.val))}) :
    IsClosed {x : X | ∃ W : Submodule ℂ E, Q W ∧ Module.finrank ℂ W = r ∧
      ∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ LinearMap.ker (P i x))} := by
  let Ω := OrthonormalFrame E r × ((i : ι) → OrthonormalFrame E (k i))
  let (s : ℕ) : CompactSpace (OrthonormalFrame E s) := compactSpace_orthonormalFrame s
  let : CompactSpace Ω := inferInstance
  let C : Set (X × Ω) := {t | ∀ i j,
    frameProjection t.2.1.val ((t.2.2 i).val j) = (t.2.2 i).val j ∧
    P i t.1 ((t.2.2 i).val j) = 0}
  have hClosed : IsClosed C := by
    have he : C = ⋂ i : ι, ⋂ j : Fin (k i),
        {t | frameProjection t.2.1.val ((t.2.2 i).val j) = (t.2.2 i).val j ∧
          P i t.1 ((t.2.2 i).val j) = 0} := by
      ext t
      simp only [C, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [he]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    let w (t : X × Ω) := t.2.1.val
    let v (t : X × Ω) := (t.2.2 i).val j
    have hw : Continuous w := continuous_subtype_val.comp continuous_snd.fst
    have hv : Continuous v :=
      (continuous_apply j).comp (continuous_subtype_val.comp ((continuous_apply i).comp
        continuous_snd.snd))
    exact (isClosed_eq (continuous_frameProjection hw hv) hv).inter
      (isClosed_eq ((hP i).comp (continuous_fst.prodMk hv)) continuous_const)
  let D : Set (X × Ω) := {t | Q (Submodule.span ℂ (Set.range t.2.1.val))}
  have hClosedD : IsClosed D := hQ.preimage continuous_snd.fst
  have hImage : IsClosed (Prod.fst '' (D ∩ C)) :=
    isClosedMap_fst_of_compactSpace _ (hClosedD.inter hClosed)
  convert hImage using 1
  ext x
  constructor
  · rintro ⟨W, hGood, hW, hInc⟩
    obtain ⟨v, hv, hvW⟩ := exists_orthonormal_family_mem_subspaces
      (fun _ : Fin r ↦ W) (fun j ↦ hW ▸ j.isLt)
    have hSpan : Submodule.span ℂ (Set.range v) = W :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hvW))
        ((finrank_span_eq_card hv.linearIndependent).trans ((Fintype.card_fin r).trans hW.symm))
    have hFrames (i : ι) := exists_orthonormal_family_mem_subspaces
      (fun _ : Fin (k i) ↦ W ⊓ LinearMap.ker (P i x)) (fun j ↦ j.isLt.trans_le (hInc i))
    choose u hu hMem using hFrames
    refine ⟨(x, ⟨⟨v, hv⟩, fun i ↦ ⟨u i, hu i⟩⟩), ⟨?_, ?_⟩, rfl⟩
    · change Q (Submodule.span ℂ (Set.range v))
      rwa [hSpan]
    · intro i j
      exact ⟨(frameProjection_eq_self_iff hv _).mpr (hSpan ▸ (hMem i j).1), (hMem i j).2⟩
  · rintro ⟨⟨_, ⟨v, u⟩⟩, ⟨hD, hC⟩, rfl⟩
    let W := Submodule.span ℂ (Set.range v.val)
    refine ⟨W, hD, (finrank_span_eq_card v.property.linearIndependent).trans (Fintype.card_fin r), ?_⟩
    intro i
    let S := Submodule.span ℂ (Set.range (u i).val)
    have hS : Module.finrank ℂ S = k i :=
      (finrank_span_eq_card (u i).property.linearIndependent).trans (Fintype.card_fin _)
    rw [← hS]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨(frameProjection_eq_self_iff v.property _).mp (hC i j).1, (hC i j).2⟩

/-- The existence of a plane of a fixed dimension meeting each of a family
of moving kernels in at least a prescribed dimension is closed. -/
theorem isClosed_exists_plane_finrank_inf_ker
    {X ι : Type*} [TopologicalSpace X] {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module ℂ (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, T2Space (F i)]
    (P : ∀ i, X → E →ₗ[ℂ] F i) (hP : ∀ i, Continuous (fun t : X × E ↦ P i t.1 t.2))
    (r : ℕ) (k : ι → ℕ) :
    IsClosed {x : X | ∃ W : Submodule ℂ E, Module.finrank ℂ W = r ∧
      ∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ LinearMap.ker (P i x))} := by
  simpa only [true_and] using
    isClosed_exists_plane_finrank_inf_ker_with_condition P hP r k (fun _ ↦ True) isClosed_univ

section FrameCoordinates

variable {n : ℕ}

private def restrictFrameCoordinates (S : Finset (Fin n)) (f : E ≃ₗ[ℂ] (Fin n → ℂ)) :
    E →ₗ[ℂ] ({j : Fin n // j ∉ S} → ℂ) :=
  LinearMap.pi (fun j ↦ (LinearMap.proj j.val).comp f.toLinearMap)

/-- Vectors in a flag step have only the selected frame coordinates. -/
def frameFlagSubspace (S : Finset (Fin n)) (f : E ≃ₗ[ℂ] (Fin n → ℂ)) : Submodule ℂ E :=
  LinearMap.ker (restrictFrameCoordinates S f)

omit [FiniteDimensional ℂ E] in
@[simp] theorem mem_frameFlagSubspace (S : Finset (Fin n)) (f : E ≃ₗ[ℂ] (Fin n → ℂ))
    (v : E) : v ∈ frameFlagSubspace S f ↔ ∀ j ∉ S, f v j = 0 := by
  constructor
  · intro hv j hj
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨j, hj⟩
  · intro hv
    apply LinearMap.mem_ker.mpr
    funext j
    exact hv j.val j.property

omit [FiniteDimensional ℂ E] in
/-- A coordinate flag step is exactly the span of the chosen frame vectors. -/
theorem frameFlagSubspace_eq_span (S : Finset (Fin n)) (f : E ≃ₗ[ℂ] (Fin n → ℂ)) :
    frameFlagSubspace S f = Submodule.span ℂ
      (Set.range fun j : S ↦ f.symm (Pi.single j.val 1)) := by
  classical
  apply le_antisymm
  · intro v hv
    have hv' := (mem_frameFlagSubspace S f v).mp hv
    have he : v = ∑ j : S, (f v j.val) • f.symm (Pi.single j.val 1) := by
      apply f.injective
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
      ext i
      by_cases hi : i ∈ S
      · rw [Finset.sum_apply, Finset.sum_eq_single (⟨i, hi⟩ : S)]
        · simp
        · intro j _ hij
          have hne : i ≠ j.val := fun h ↦ hij (Subtype.ext h.symm)
          simp [hne]
        · simp
      · rw [hv' i hi, Finset.sum_apply]
        symm
        apply Finset.sum_eq_zero
        intro j _
        have hne : i ≠ j.val := fun h ↦ hi (h.symm ▸ j.property)
        simp [hne]
    rw [he]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change f.symm (Pi.single j.val 1) ∈ frameFlagSubspace S f
    rw [mem_frameFlagSubspace, LinearEquiv.apply_symm_apply]
    intro k hk
    simp [show k ≠ j.val from fun h ↦ hk (h.symm ▸ j.property)]

/-- Existence of common incidences for continuous moving flags, described
in arbitrary complex frames, is preserved under limits. -/
theorem isClosed_exists_plane_finrank_inf_frameFlagSubspace
    {X ι : Type*} [TopologicalSpace X] (S : ι → Finset (Fin n))
    (f : ι → X → E ≃ₗ[ℂ] (Fin n → ℂ))
    (hf : ∀ i, Continuous (fun t : X × E ↦ f i t.1 t.2))
    (r : ℕ) (k : ι → ℕ) :
    IsClosed {x : X | ∃ W : Submodule ℂ E, Module.finrank ℂ W = r ∧
      ∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ frameFlagSubspace (S i) (f i x))} := by
  apply isClosed_exists_plane_finrank_inf_ker (fun i x ↦ restrictFrameCoordinates (S i) (f i x))
    _ r k
  intro i
  exact continuous_pi fun j ↦ (continuous_apply j.val).comp (hf i)

end FrameCoordinates

end QtSelection.LR.Horn
