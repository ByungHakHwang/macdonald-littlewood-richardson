module

public import QtSelection.Algebra.GradedFreeCover
public import QtSelection.Algebra.GradedLocalizationMapDetection
public import QtSelection.Algebra.LocalBasisFromGenerators
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Homogeneous bases from projectivity at a local ring
-/

public section

noncomputable section

open DirectSum

namespace QtSelection.Algebra

variable {R T M M' : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']
  [Module T M'] [IsScalarTower R T M']
variable (S : Submonoid R) [IsLocalization S T]
variable (lM : M →ₗ[R] M') [IsLocalizedModule S lM]

private def localizationFreeMap (ι : Type*) : (ι → R) →ₗ[R] (ι → T) :=
  LinearMap.pi fun i : ι ↦ Algebra.linearMap R T ∘ₗ LinearMap.proj i

private theorem localizationFreeMap_apply {ι : Type*} (x : ι → R) (i : ι) :
    localizationFreeMap (T := T) ι x i = algebraMap R T (x i) := rfl

private instance localizationFreeMap_isLocalizedModule (ι : Type*) [Finite ι] :
    IsLocalizedModule S (localizationFreeMap (T := T) ι) := by
  unfold localizationFreeMap
  infer_instance

private theorem map_localized_homogeneousFreeMap {ι : Type*} [Fintype ι] (v : ι → M) :
    IsLocalizedModule.map S (localizationFreeMap (T := T) ι) lM (homogeneousFreeMap v) =
      (homogeneousFreeMap (lM ∘ v) : (ι → T) →ₗ[T] M').restrictScalars R := by
  apply IsLocalizedModule.linearMap_ext S (localizationFreeMap (T := T) ι) lM
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.restrictScalars_apply,
    homogeneousFreeMap_apply, map_sum, map_smul, localizationFreeMap_apply, Function.comp_apply,
    algebraMap_smul]

variable (ringGrade : ℕ → AddSubmonoid R) (moduleGrade : ℕ → AddSubmonoid M)
  [Decomposition ringGrade] [Decomposition moduleGrade] [SetLike.GradedMonoid ringGrade]
  [SetLike.GradedSMul ringGrade moduleGrade]
variable [IsLocalRing T] [Module.Finite R M] [Module.Projective T M']
variable (hS : ∀ s : S, IsUnit (decompose ringGrade (s : R) 0 : R))

include T lM hS in
/-- A finite nonnegatively graded module becomes graded free if it becomes
projective over a local ring after inverting scalars with unit constant
component. A lower bound on its nonzero degrees is inherited by the basis. -/
theorem exists_shiftedFreeEquiv_of_localized_projective (d₀ : ℕ)
    (hBound : ∀ d < d₀, moduleGrade d = ⊥) :
    ∃ (k : ℕ) (shift : Fin k → ℕ) (e : (Fin k → R) ≃ₗ[R] M),
      (∀ i, d₀ ≤ shift i) ∧ ∀ d x, x ∈ shiftedFreeGrade ringGrade shift d ↔ e x ∈ moduleGrade d := by
  classical
  obtain ⟨k, shift, g, hSpan, hg⟩ := exists_homogeneousGenerators (R := R) moduleGrade
  have hSpan' : Submodule.span T (Set.range (lM ∘ g)) = ⊤ := by
    rw [Set.range_comp]
    exact span_eq_top_of_isLocalizedModule T S lM hSpan
  let : Module.Finite T M' := ⟨by
    rw [← hSpan']
    exact Submodule.fg_span (Set.finite_range _)⟩
  obtain ⟨F, b, hb⟩ := exists_finset_basis_of_span_of_flat (lM ∘ g) hSpan'
  let iF := (Fintype.equivFin ↥F).symm
  let u : Fin (Fintype.card ↥F) → ℕ := fun i ↦ shift (iF i)
  let v : Fin (Fintype.card ↥F) → M := fun i ↦ g (iF i)
  let b' := b.reindex iF.symm
  have hv : lM ∘ v = b' := by
    funext i
    change lM (g (iF i)) = b.reindex iF.symm i
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact (hb (iF i)).symm
  let f := homogeneousFreeMap (R := R) v
  have hGr : ∀ j x, x ∈ shiftedFreeGrade ringGrade u j → f x ∈ moduleGrade j :=
    fun _ _ hx ↦ homogeneousFreeMap_mem ringGrade moduleGrade u v (fun i ↦ hg (iF i)) hx
  have hLoc : Function.Bijective
      (IsLocalizedModule.map S (localizationFreeMap (T := T) (Fin (Fintype.card ↥F))) lM f) := by
    rw [map_localized_homogeneousFreeMap S lM, hv]
    change Function.Bijective (homogeneousFreeMap (R := T) (fun i ↦ b' i))
    have he : (homogeneousFreeMap (fun i ↦ b' i) : (Fin (Fintype.card ↥F) → T) → M') = b'.equivFun.symm := by
      funext x
      rw [homogeneousFreeMap_apply, Module.Basis.equivFun_symm_apply]
    rw [he]
    exact b'.equivFun.symm.bijective
  have hBij : Function.Bijective f :=
    bijective_of_localizedMap_of_unit_gradeZero ringGrade (shiftedFreeGrade ringGrade u) moduleGrade
      S (localizationFreeMap (T := T) _) lM hS f hGr hLoc
  refine ⟨_, u, LinearEquiv.ofBijective f hBij, ?_, ?_⟩
  · intro i
    by_contra! hi
    have hm := hg (iF i)
    change v i ∈ moduleGrade (u i) at hm
    rw [hBound (u i) hi] at hm
    have hz : v i = 0 := AddSubmonoid.mem_bot.mp hm
    apply b'.ne_zero i
    rw [← hv, Function.comp_apply, hz, map_zero]
  · intro d x
    change x ∈ shiftedFreeGrade ringGrade u d ↔ f x ∈ moduleGrade d
    refine ⟨hGr d x, fun hx ↦ ?_⟩
    have h := map_component_of_preserves_grade (shiftedFreeGrade ringGrade u) moduleGrade f hGr d x
    rw [DirectSum.decompose_of_mem_same moduleGrade hx] at h
    rw [← hBij.1 h]
    exact (decompose (shiftedFreeGrade ringGrade u) x d).2

end QtSelection.Algebra
