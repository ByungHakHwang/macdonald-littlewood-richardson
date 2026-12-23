import Mathlib.RepresentationTheory.Character

/-!
# Pairing a weighted trace with an ordinary character

The weighted character pairing is the trace of postcomposition followed
by averaging on the linear Hom space. It therefore vanishes when there
are no equivariant maps from the character being tested.
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace QtSelection.Geometry.Character

variable {K : Type*} [Field K]

private def prePost {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (a : Module.End K U) (b : Module.End K V) : Module.End K (U →ₗ[K] V) :=
  (LinearMap.llcomp K U V V b).comp (LinearMap.lcomp K V a)

set_option maxHeartbeats 800000 in
private theorem trace_prePost {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V]
    [Module K V] [FiniteDimensional K U] [FiniteDimensional K V]
    (a : Module.End K U) (b : Module.End K V) :
    LinearMap.trace K (U →ₗ[K] V) (prePost a b) =
      LinearMap.trace K V b * LinearMap.trace K U a := by
  let e := dualTensorHomEquiv K U V
  let T : Module.End K (Module.Dual K U ⊗[K] V) := TensorProduct.map (Module.Dual.transpose a) b
  have hc : e.toLinearMap.comp T = (prePost a b).comp e.toLinearMap := by
    apply TensorProduct.ext'
    intro f v
    apply LinearMap.ext
    intro u
    change e (TensorProduct.map (Module.Dual.transpose a) b (f ⊗ₜ[K] v)) u =
      b (e (f ⊗ₜ[K] v) (a u))
    rw [TensorProduct.map_tmul]
    simp only [e, dualTensorHomEquiv_tmul, Module.Dual.transpose_apply, LinearMap.comp_apply, map_smul]
  have hconj : e.conj T = prePost a b := by
    apply LinearMap.ext
    intro f
    have hf := DFunLike.congr_fun hc (e.symm f)
    change e (T (e.symm f)) = prePost a b (e (e.symm f)) at hf
    rw [e.apply_symm_apply] at hf
    exact hf
  refine (congrArg (LinearMap.trace K _) hconj.symm).trans ?_
  apply (LinearMap.trace_conj' (R := K) (M := Module.Dual K U ⊗[K] V) (N := U →ₗ[K] V) T e).trans
  change LinearMap.trace K (Module.Dual K U ⊗[K] V)
    (TensorProduct.map (Module.Dual.transpose a) b) = _
  rw [LinearMap.trace_tensorProduct', LinearMap.trace_transpose', mul_comm]

/-- The average of a weighted trace against an ordinary test character
vanishes if the test representation has no equivariant maps into the target. -/
theorem twistedCharacterPairing_eq_zero_of_finrank_hom_eq_zero [CharZero K]
    {G : Type*} [Group G] [Fintype G] (U V : FDRep K G) (T : Module.End K V)
    (h : Module.finrank K (U ⟶ V) = 0) :
    (Nat.card G : K)⁻¹ * ∑ g : G,
      LinearMap.trace K V (T * V.ρ g) * U.character g⁻¹ = 0 := by
  let ρ := Representation.linHom U.ρ V.ρ
  let F : Module.End K (U →ₗ[K] V) := LinearMap.llcomp K U V V T
  have hc : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let _ : Invertible (Fintype.card G : K) := invertibleOfNonzero hc
  have hHom : Subsingleton (U ⟶ V) := Module.finrank_zero_iff.mp h
  have hzero : ρ.averageMap = 0 := by
    apply LinearMap.ext
    intro f
    let y : ρ.invariants := ⟨ρ.averageMap f, ρ.averageMap_invariant f⟩
    let e := Representation.linHom.invariantsEquivFDRepHom U V
    have hy : y = 0 := e.injective (Subsingleton.elim (e y) (e 0))
    exact congrArg Subtype.val hy
  have havg : ρ.averageMap = (Fintype.card G : K)⁻¹ • ∑ g : G, ρ g := by
    rw [Representation.averageMap, GroupAlgebra.average, map_smul, invOf_eq_inv, map_sum]
    simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
  have htrace : LinearMap.trace K (U →ₗ[K] V) (F * ρ.averageMap) = 0 := by
    rw [hzero, mul_zero, map_zero]
  rw [havg, mul_smul_comm, Finset.mul_sum, map_smul, map_sum] at htrace
  rw [Nat.card_eq_fintype_card]
  have hterm (g : G) : F * ρ g = prePost (U.ρ g⁻¹) (T * V.ρ g) := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    simp only [F, ρ, prePost, Module.End.mul_apply, LinearMap.llcomp_apply,
      Representation.linHom_apply, LinearMap.comp_apply, LinearMap.lcomp_apply]
  simp_rw [hterm, trace_prePost] at htrace
  exact htrace

end QtSelection.Geometry.Character
