module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Orthogonal projection using an invertible Gram block

The one-vector Gram–Schmidt construction works over a commutative ring
when the selected Gram determinant is a unit. Its characterization by
orthogonality and a span condition gives compatibility with specialization.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Jack

open scoped Matrix
open Finset
open LinearMap (BilinForm)

section Projection

variable {ι R V : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [AddCommGroup V] [Module R V]

/-- The matrix of the form on the vectors to be removed by projection. -/
def gramBlock (B : BilinForm R V) (b : ι → V) : Matrix ι ι R :=
  fun i j ↦ B (b i) (b j)

/-- The component orthogonal to the chosen span, with Gram coefficients solved by matrix inverse. -/
def orthogonalMonic (B : BilinForm R V) (b : ι → V) (v : V) : V :=
  v - ∑ j, (((gramBlock B b)⁻¹) *ᵥ (fun i ↦ B (b i) v)) j • b j

theorem orthogonalMonic_sub_mem_span (B : BilinForm R V) (b : ι → V) (v : V) :
    orthogonalMonic B b v - v ∈ Submodule.span R (Set.range b) := by
  rw [orthogonalMonic, sub_right_comm, sub_self, zero_sub]
  exact (Submodule.span R (Set.range b)).neg_mem <|
    (Submodule.span R (Set.range b)).sum_mem (fun j _ ↦
      (Submodule.span R (Set.range b)).smul_mem _ (Submodule.subset_span (Set.mem_range_self _)))

theorem bilinear_orthogonalMonic (B : BilinForm R V) (b : ι → V) (v : V)
    (h : IsUnit (gramBlock B b).det) (i : ι) :
    B (b i) (orthogonalMonic B b v) = 0 := by
  let A := gramBlock B b
  let z : ι → R := fun j ↦ B (b j) v
  have hvec : A *ᵥ (A⁻¹ *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A h, Matrix.one_mulVec]
  rw [orthogonalMonic, map_sub, map_sum, sub_eq_zero]
  simp only [map_smul, smul_eq_mul]
  calc
    z i = (A *ᵥ (A⁻¹ *ᵥ z)) i := (congrFun hvec i).symm
    _ = _ := sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Pairing with the chosen vectors determines an element of their span. -/
theorem eq_zero_of_mem_span_of_bilinear_zero
    (B : BilinForm R V) (b : ι → V) (h : IsUnit (gramBlock B b).det) {v : V}
    (hv : v ∈ Submodule.span R (Set.range b)) (hpair : ∀ i, B (b i) v = 0) : v = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hv
  have hz : (gramBlock B b) *ᵥ c = 0 := by
    funext i
    have hi := hpair i
    rw [← hc, map_sum] at hi
    simp only [map_smul, smul_eq_mul] at hi
    calc
      (gramBlock B b *ᵥ c) i = ∑ j, c j * B (b i) (b j) :=
        sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = 0 := hi
  have hz' : c = 0 := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr h) (hz.trans (Matrix.mulVec_zero _).symm)
  rw [← hc, hz']
  simp

/-- The projection is the unique vector with the given monic part and orthogonality equations. -/
theorem eq_orthogonalMonic_of_sub_mem_span
    (B : BilinForm R V) (b : ι → V) (v w : V)
    (h : IsUnit (gramBlock B b).det)
    (hw : w - v ∈ Submodule.span R (Set.range b))
    (ho : ∀ i, B (b i) w = 0) : w = orthogonalMonic B b v := by
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_span_of_bilinear_zero B b h
  · simpa only [sub_sub_sub_cancel_right] using
      Submodule.sub_mem _ hw (orthogonalMonic_sub_mem_span B b v)
  · intro i
    rw [map_sub, ho, bilinear_orthogonalMonic B b v h i, sub_zero]

variable {S W : Type*} [CommRing S] [AddCommGroup W] [Module S W]

/-- The projection commutes with coefficient maps carrying the Gram block and the input vector. -/
theorem map_orthogonalMonic (f : R →+* S) (e : V →ₛₗ[f] W)
    (B : BilinForm R V) (D : BilinForm S W) (b : ι → V) (v : V)
    (h : IsUnit (gramBlock B b).det)
    (he : ∀ x y, D (e x) (e y) = f (B x y)) :
    e (orthogonalMonic B b v) = orthogonalMonic D (e ∘ b) (e v) := by
  apply eq_orthogonalMonic_of_sub_mem_span
  · suffices hmap : gramBlock D (e ∘ b) = (gramBlock B b).map f by
      rw [hmap]
      change IsUnit (f.mapMatrix (gramBlock B b)).det
      rw [← RingHom.map_det]
      exact h.map f
    exact Matrix.ext fun i j ↦ he (b i) (b j)
  · rw [← map_sub]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (orthogonalMonic_sub_mem_span B b v)
    refine (Submodule.mem_span_range_iff_exists_fun S).mpr ⟨f ∘ c, ?_⟩
    rw [← hc, map_sum]
    simp only [map_smulₛₗ, Function.comp_apply]
  · intro i
    rw [Function.comp_apply, he, bilinear_orthogonalMonic B b v h i, map_zero]

end Projection

section Positivity

variable {ι K V : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- Every Gram block of a linearly independent family is invertible for a positive definite form. -/
theorem gramBlock_det_ne_zero_of_pos (B : BilinForm K V) (b : ι → V)
    (hb : LinearIndependent K b) (hB : ∀ x : V, x ≠ 0 → 0 < B x x) :
    (gramBlock B b).det ≠ 0 := by
  classical
  have hinj : Function.Injective (gramBlock B b).mulVec := by
    change Function.Injective (gramBlock B b).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro c hc
    let x := ∑ i, c i • b i
    have hpair (i : ι) : B (b i) x = 0 := by
      have hi := congrFun hc i
      change (∑ j, B (b i) (b j) * c j) = 0 at hi
      simpa only [x, map_sum, map_smul, smul_eq_mul, mul_comm] using hi
    have hxx : B x x = 0 := by
      calc
        B x x = B (∑ i, c i • b i) x := rfl
        _ = 0 := by
          simp only [LinearMap.map_sum₂, map_smul, LinearMap.smul_apply, hpair, smul_zero,
            sum_const_zero]
    have hx : x = 0 := by
      by_contra hn
      exact (hB x hn).ne' hxx
    exact funext ((Fintype.linearIndependent_iff.mp hb) _ hx)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj))

end Positivity

end QtSelection.Jack
