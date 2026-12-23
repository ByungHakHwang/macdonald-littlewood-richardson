import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Comparing coordinate differences and a matching ideal
-/

open scoped TensorProduct

namespace QtSelection.Geometry.Punctual

universe u

noncomputable section

variable {R P A B : Type u} [CommRing R] [CommRing P] [CommRing A] [CommRing B]
variable [Algebra R P] [Algebra R A] [Algebra R B]
variable (a : P →ₐ[R] A) (b : P →ₐ[R] B)

local notation "left" => (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)
local notation "right" => (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)
local notation "K" => Ideal.map a.toRingHom (RingHom.ker b.toRingHom)

/-- The ideal imposing agreement of the two ordered-coordinate evaluations. -/
def tensorMatchingDifferenceIdeal : Ideal (A ⊗[R] B) :=
  Ideal.span (Set.range fun p : P ↦ left (a p) - right (b p))

local notation "D" => tensorMatchingDifferenceIdeal a b

/-- Equating the two evaluations in the tensor over the coefficient ring
gives the actual matching quotient when the output evaluation is surjective. -/
def tensorMatchingQuotientEquiv (hb : Function.Surjective b) :
    ((A ⊗[R] B) ⧸ D) ≃ₐ[R] (A ⧸ K) := by
  let u := Ideal.Quotient.mkₐ R K
  let v := Ideal.Quotient.mkₐ R D
  have haZero : RingHom.ker b.toRingHom ≤ RingHom.ker (u.comp a).toRingHom := by
    intro p hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem a.toRingHom hp)
  let r : B →ₐ[R] (A ⧸ K) :=
    (Ideal.Quotient.liftₐ (RingHom.ker b.toRingHom) (u.comp a) haZero).comp
      (Ideal.quotientKerAlgEquivOfSurjective hb).symm.toAlgHom
  have hAgree (p : P) : r (b p) = u (a p) := by
    change Ideal.Quotient.liftₐ (RingHom.ker b.toRingHom) (u.comp a) haZero
      ((Ideal.quotientKerAlgEquivOfSurjective hb).symm (b p)) = _
    rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
    rfl
  let t := Algebra.TensorProduct.lift u r (fun _ _ ↦ Commute.all _ _)
  have hKill : D ≤ RingHom.ker t.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change t (left (a p) - right (b p)) = 0
    rw [map_sub]
    change t (a p ⊗ₜ[R] 1) - t (1 ⊗ₜ[R] b p) = 0
    simp only [t, Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul, hAgree, sub_self]
  let f : ((A ⊗[R] B) ⧸ D) →ₐ[R] (A ⧸ K) := Ideal.Quotient.liftₐ D t hKill
  have hEq (p : P) : v (left (a p)) = v (right (b p)) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨p, rfl⟩)
  have hBack : K ≤ RingHom.ker (v.comp left).toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change b p = 0 at hp
    change v (left (a p)) = 0
    rw [hEq, hp, map_zero, map_zero]
  let g : (A ⧸ K) →ₐ[R] ((A ⊗[R] B) ⧸ D) := Ideal.Quotient.liftₐ K (v.comp left) hBack
  have hFleft (x : A) : f (v (left x)) = u x := by
    change t (x ⊗ₜ[R] 1) = u x
    simp only [t, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have hFright (y : B) : f (v (right y)) = r y := by
    change t (1 ⊗ₜ[R] y) = r y
    simp only [t, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  have hG (x : A) : g (u x) = v (left x) := by rfl
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · ext1 s
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective R K s
    exact (congrArg f (hG x)).trans (hFleft x)
  · have hTensor : (g.comp f).comp v = v := by
      apply Algebra.TensorProduct.ext
      · ext1 x
        change g (f (v (left x))) = v (left x)
        rw [hFleft, hG]
      · ext1 y
        obtain ⟨p, rfl⟩ := hb y
        change g (f (v (right (b p)))) = v (right (b p))
        rw [hFright, hAgree, hG, hEq]
    ext1 s
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective R D s
    exact DFunLike.congr_fun hTensor x

end

end QtSelection.Geometry.Punctual
