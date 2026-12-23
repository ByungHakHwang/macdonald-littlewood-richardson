import QtSelection.Geometry.Polygraph.FreeSubmoduleDescent
import QtSelection.Geometry.Polygraph.CommonBasisExtension

/-!
# Freeness when two nested kernels agree at height one
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable {R M α β : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]

/-- Basis vectors of a free submodule and lifts from the quotient by a larger
submodule form a basis if the two kernels agree off each prime divisor. -/
def basisOfNestedKernelAndQuotient (I J : Submodule R M) (hIJ : I ≤ J)
    (bI : Module.Basis α R I) (bQ : Module.Basis β R (M ⧸ J))
    (v : β → M) (hv : ∀ i, J.mkQ (v i) = bQ i)
    (h0 : ∀ x ∈ J, ∃ s : R, s ≠ 0 ∧ s • x ∈ I)
    (hLoc : ∀ (p : R), Prime p → ∀ x ∈ J, ∃ s : R, ¬p ∣ s ∧ s • x ∈ I) :
    Module.Basis (α ⊕ β) R M := by
  let b (i : α) : M := (bI i).val
  let liftQ := bQ.constr R v
  have hRight : J.mkQ.comp liftQ = LinearMap.id := by
    apply bQ.ext
    intro i
    simp [liftQ, hv i]
  have hSpanLeft : Submodule.span R (Set.range b) = I := by
    change Submodule.span R (Set.range (I.subtype ∘ bI)) = I
    rw [Set.range_comp, ← Submodule.map_span, bI.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hSpanRight : Submodule.span R (Set.range v) = LinearMap.range liftQ := by
    have hh : v = liftQ ∘ bQ := by
      funext i
      simp [liftQ]
    conv_lhs => rw [hh]
    rw [Set.range_comp, ← Submodule.map_span, bQ.span_eq, Submodule.map_top]
  have hvIndependent : LinearIndependent R v := by
    have hh : LinearIndependent R (J.mkQ ∘ v) := by
      rw [show J.mkQ ∘ v = bQ from funext hv]
      exact bQ.linearIndependent
    exact hh.of_comp J.mkQ
  have hDisjoint : Disjoint (Submodule.span R (Set.range b)) (Submodule.span R (Set.range v)) := by
    rw [hSpanLeft, hSpanRight, Submodule.disjoint_def]
    intro x hx h
    obtain ⟨a, rfl⟩ := h
    have hz : J.mkQ (liftQ a) = 0 := (Submodule.Quotient.mk_eq_zero (p := J)).mpr (hIJ hx)
    have he : J.mkQ (liftQ a) = a := DFunLike.congr_fun hRight a
    rw [he] at hz
    rw [hz, map_zero]
  let c := Sum.elim b v
  have hI : LinearIndependent R c :=
    (bI.linearIndependent.map' I.subtype (Submodule.ker_subtype _)).sum_type hvIndependent hDisjoint
  let W := Submodule.span R (Set.range c)
  have hSpan : W = I ⊔ LinearMap.range liftQ := by
    change Submodule.span R (Set.range c) = _
    rw [show Set.range c = Set.range b ∪ Set.range v from Set.Sum.elim_range _ _,
      Submodule.span_union, hSpanLeft, hSpanRight]
  have hClear (x : M) (s : R)
      (hs : s • (x - liftQ (J.mkQ x)) ∈ I) : s • x ∈ W := by
    rw [hSpan]
    refine Submodule.mem_sup.mpr ⟨_, hs, s • liftQ (J.mkQ x), ?_, ?_⟩
    · exact (LinearMap.range liftQ).smul_mem s ⟨_, rfl⟩
    · rw [smul_sub, sub_add_cancel]
  have hRem (x : M) : x - liftQ (J.mkQ x) ∈ J := by
    apply (Submodule.Quotient.mk_eq_zero (p := J)).mp
    change J.mkQ (x - liftQ (J.mkQ x)) = 0
    rw [map_sub, show J.mkQ (liftQ (J.mkQ x)) = J.mkQ x from DFunLike.congr_fun hRight (J.mkQ x), sub_self]
  let F := FractionRing R
  let D := nonZeroDivisors R
  let f := LocalizedModule.mkLinearMap D M
  let U := Submodule.span F (Set.range fun i ↦ f (c i))
  have hf : Function.Injective f := by
    apply (IsLocalizedModule.injective_iff_isRegular D f).mpr
    intro s
    exact (IsRegular.of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s.property)).isSMulRegular
  have hs (r : R) (x : M) : f (r • x) = (algebraMap R F r) • f x := by
    rw [map_smul, algebraMap_smul]
  have hI' : LinearIndependent F (fun i ↦ f (c i)) := hI.of_isLocalizedModule F D f
  have hWF : W ≤ (U.restrictScalars R).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  have hF (x : M) : f x ∈ U := by
    obtain ⟨s, hs₀, hs₁⟩ := h0 _ (hRem x)
    have h := hWF (hClear x s hs₁)
    change f (s • x) ∈ U at h
    rw [hs] at h
    have hne : algebraMap R F s ≠ 0 := fun ez ↦
      hs₀ (IsFractionRing.injective R F (ez.trans (map_zero _).symm))
    have hi := U.smul_mem (algebraMap R F s)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hi
  exact basisOfClearsAwayFromPrimes f.toAddMonoidHom hf hs c hI' hF fun x p hp ↦ by
    obtain ⟨s, hs₀, hs₁⟩ := hLoc p hp _ (hRem x)
    exact ⟨s, hs₀, hClear x s hs₁⟩

end QtSelection.Geometry.Polygraph
