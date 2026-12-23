import QtSelection.Geometry.Polygraph.PartialEliminationQuotientBasis
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Kernel bases compatible with selected spans

If a subset of an ambient basis maps bijectively onto a quotient basis,
the other basis vectors can be corrected by the induced linear section.
The corrected kernel basis preserves each selected span compatible with
the same matching of basis vectors.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open Module

variable {K M N β γ : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]
variable (b : Basis β K M) (c : Basis γ K N) (i : γ ↪ β)
variable (f : M →ₗ[K] N) (hf : ∀ j, f (b (i j)) = c j)

/-- Lift each quotient basis vector to its designated ambient basis vector. -/
def splitBasisSection : N →ₗ[K] M := c.constr K (b ∘ i)

@[simp]
theorem splitBasisSection_apply_basis (j : γ) : splitBasisSection b c i (c j) = b (i j) :=
  c.constr_basis K _ j

include hf in
private theorem splitBasisSection_rightInverse : Function.RightInverse (splitBasisSection b c i) f := by
  have h : f.comp (splitBasisSection b c i) = LinearMap.id := by
    apply c.ext
    intro j
    rw [LinearMap.comp_apply, splitBasisSection_apply_basis, hf, LinearMap.id_apply]
  exact DFunLike.congr_fun h

/-- Correct a vector by subtracting the lift of its image. -/
def splitBasisKernelProjection : M →ₗ[K] f.ker :=
  (LinearMap.id - (splitBasisSection b c i).comp f).codRestrict f.ker fun x ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
      splitBasisSection_rightInverse b c i f hf, sub_self]

@[simp]
theorem splitBasisKernelProjection_coe (x : M) :
    (splitBasisKernelProjection b c i f hf x : M) = x - splitBasisSection b c i (f x) := rfl

private theorem splitBasisKernelProjection_surjective :
    Function.Surjective (splitBasisKernelProjection b c i f hf) := by
  intro x
  refine ⟨x.val, Subtype.ext ?_⟩
  have hx := LinearMap.mem_ker.mp x.property
  rw [splitBasisKernelProjection_coe, hx, map_zero, sub_zero]

private theorem range_splitBasisSection : LinearMap.range (splitBasisSection b c i) =
    Submodule.span K (b '' Set.range i) := by
  rw [← Submodule.map_top, ← c.span_eq, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨i j, ⟨j, rfl⟩, (splitBasisSection_apply_basis b c i j).symm⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨c j, ⟨j, rfl⟩, splitBasisSection_apply_basis b c i j⟩

private theorem ker_splitBasisKernelProjection : (splitBasisKernelProjection b c i f hf).ker =
    Submodule.span K (b '' Set.range i) := by
  rw [← range_splitBasisSection b c i]
  apply le_antisymm
  · intro x hx
    have h := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    change x - splitBasisSection b c i (f x) = 0 at h
    exact ⟨f x, (sub_eq_zero.mp h).symm⟩
  · rintro _ ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change splitBasisSection b c i y - splitBasisSection b c i (f (splitBasisSection b c i y)) = 0
    rw [splitBasisSection_rightInverse b c i f hf y, sub_self]

/-- Correcting the unmatched ambient basis vectors gives a basis of the kernel. -/
def splitBasisKernel : Basis {j : β // j ∉ Set.range i} K f.ker :=
  let p := splitBasisKernelProjection b c i f hf
  let S := Submodule.span K (b '' Set.range i)
  (basisQuotientSpanComplement b S (Set.range i) rfl).map
    ((Submodule.quotEquivOfEq _ _ (ker_splitBasisKernelProjection b c i f hf).symm).trans
      (p.quotKerEquivOfSurjective (splitBasisKernelProjection_surjective b c i f hf)))

@[simp]
theorem splitBasisKernel_apply (j : {j : β // j ∉ Set.range i}) :
    splitBasisKernel b c i f hf j = splitBasisKernelProjection b c i f hf (b j.val) := by
  rw [splitBasisKernel, Basis.map_apply, basisQuotientSpanComplement_apply, LinearEquiv.trans_apply,
      show (Submodule.span K (b '' Set.range i)).mkQ (b j.val) = Submodule.Quotient.mk (b j.val) from rfl,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- When a selected span maps into the span of the corresponding quotient
basis vectors, the corrected kernel basis spans its intersection with the kernel. -/
theorem splitBasisKernel_span_inf (T : Set β)
    (hT : (Submodule.span K (b '' T)).map f ≤ Submodule.span K (c '' (i ⁻¹' T))) :
    Submodule.span K ((fun j : {j : β // j ∉ Set.range i} ↦
      (splitBasisKernel b c i f hf j : M)) '' {j | j.val ∈ T}) =
      Submodule.span K (b '' T) ⊓ f.ker := by
  let W := Submodule.span K (b '' T)
  let s := splitBasisSection b c i
  let p : M →ₗ[K] M := f.ker.subtype.comp (splitBasisKernelProjection b c i f hf)
  have hp (x : M) : p x = x - s (f x) := rfl
  have hs : (Submodule.span K (c '' (i ⁻¹' T))).map s ≤ W := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    rw [show s (c j) = b (i j) from splitBasisSection_apply_basis b c i j]
    exact Submodule.subset_span ⟨i j, hj, rfl⟩
  have hmap : W.map p = W ⊓ f.ker := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, (splitBasisKernelProjection b c i f hf x).property⟩
      rw [hp]
      exact W.sub_mem hx (hs ⟨f x, hT ⟨x, hx, rfl⟩, rfl⟩)
    · intro x hx
      refine ⟨x, hx.1, ?_⟩
      rw [hp, LinearMap.mem_ker.mp hx.2, map_zero, sub_zero]
  rw [← hmap, Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨b j.val, ⟨j.val, hj, rfl⟩,
      (congrArg Subtype.val (splitBasisKernel_apply b c i f hf j)).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    by_cases hi : j ∈ Set.range i
    · obtain ⟨k, rfl⟩ := hi
      rw [hp, hf, show s (c k) = b (i k) from splitBasisSection_apply_basis b c i k, sub_self]
      exact Submodule.zero_mem _
    · apply Submodule.subset_span
      exact ⟨⟨j, hi⟩, hj, congrArg Subtype.val (splitBasisKernel_apply b c i f hf ⟨j, hi⟩)⟩

end QtSelection.Geometry.Polygraph
