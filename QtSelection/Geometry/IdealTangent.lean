import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# First-order lifts of an ideal

A lift of an ideal to the dual numbers is specified by its reduction and
its intersection with the square-zero ideal. Such lifts correspond to
linear maps from the original ideal to the quotient.
-/

namespace QtSelection.Geometry

open TrivSqZeroExt

variable {B : Type*} [CommRing B]

/-- The reduction and square-zero intersection conditions on a first-order ideal. -/
structure IsTangentLift (I : Ideal B) (J : Ideal (DualNumber B)) : Prop where
  exists_mem_iff (b : B) : (∃ c : B, (⟨b, c⟩ : DualNumber B) ∈ J) ↔ b ∈ I
  inr_mem_iff (c : B) : (inr c : DualNumber B) ∈ J ↔ c ∈ I

variable {I : Ideal B} {J : Ideal (DualNumber B)}

/-- The reduction condition is equality of the image ideal under the scalar projection. -/
theorem IsTangentLift.map_fst_eq (h : IsTangentLift I J) :
    J.map (fstHom B B B).toRingHom = I := by
  ext b
  rw [Ideal.mem_map_iff_of_surjective _ fst_surjective, ← h.exists_mem_iff b]
  constructor
  · rintro ⟨⟨x, c⟩, hxc, rfl⟩
    exact ⟨c, hxc⟩
  · rintro ⟨c, hc⟩
    exact ⟨⟨b, c⟩, hc, rfl⟩

/-- The ideal in the fibre with tangent map `φ`: its elements `b + ε*c` satisfy
`b ∈ I` and `[c] = -φ b`. -/
def idealOfHom (I : Ideal B) (φ : I →ₗ[B] B ⧸ I) : Ideal (DualNumber B) where
  carrier := {v | ∃ h : v.fst ∈ I, Ideal.Quotient.mk I v.snd = -φ ⟨v.fst, h⟩}
  zero_mem' := ⟨I.zero_mem, by
    change Ideal.Quotient.mk I 0 = -φ 0
    rw [map_zero, map_zero, neg_zero]⟩
  add_mem' {u v} hu hv := by
    obtain ⟨hu, hu'⟩ := hu
    obtain ⟨hv, hv'⟩ := hv
    refine ⟨I.add_mem hu hv, ?_⟩
    change Ideal.Quotient.mk I (u.snd + v.snd) = -φ ((⟨u.fst, hu⟩ : I) + ⟨v.fst, hv⟩)
    rw [map_add, hu', hv', map_add, neg_add]
  smul_mem' u v hv := by
    obtain ⟨hv, hv'⟩ := hv
    refine ⟨I.mul_mem_left _ hv, ?_⟩
    change Ideal.Quotient.mk I (u.fst * v.snd + u.snd * v.fst) =
      -φ (u.fst • (⟨v.fst, hv⟩ : I))
    have hz : Ideal.Quotient.mk I (u.snd * v.fst) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left _ hv)
    rw [map_add, hz, add_zero, map_mul, hv', map_smul, mul_neg]
    rfl

theorem mem_idealOfHom_iff (φ : I →ₗ[B] B ⧸ I) (v : DualNumber B) :
    v ∈ idealOfHom I φ ↔ ∃ h : v.fst ∈ I, Ideal.Quotient.mk I v.snd = -φ ⟨v.fst, h⟩ :=
  Iff.rfl

theorem IsTangentLift.idealOfHom (I : Ideal B) (φ : I →ₗ[B] B ⧸ I) :
    IsTangentLift I (idealOfHom I φ) where
  exists_mem_iff b := by
    constructor
    · rintro ⟨c, hb, _⟩
      exact hb
    · intro hb
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (-φ ⟨b, hb⟩)
      exact ⟨c, hb, hc⟩
  inr_mem_iff c := by
    constructor
    · rintro ⟨_, hc⟩
      change Ideal.Quotient.mk I c = -φ 0 at hc
      rw [map_zero, neg_zero] at hc
      exact Ideal.Quotient.eq_zero_iff_mem.mp hc
    · intro hc
      refine ⟨I.zero_mem, ?_⟩
      change Ideal.Quotient.mk I c = -φ 0
      rw [map_zero, neg_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hc

private theorem quotient_snd_eq {b c c' : B} (h : IsTangentLift I J)
    (hc : (⟨b, c⟩ : DualNumber B) ∈ J) (hc' : (⟨b, c'⟩ : DualNumber B) ∈ J) :
    Ideal.Quotient.mk I c = Ideal.Quotient.mk I c' := by
  apply Ideal.Quotient.eq.mpr
  apply (h.inr_mem_iff (c - c')).mp
  convert J.sub_mem hc hc' using 1
  apply TrivSqZeroExt.ext
  · change 0 = b - b
    rw [sub_self]
  · rfl

private noncomputable def liftCoefficient (h : IsTangentLift I J) (b : I) : B :=
  Classical.choose ((h.exists_mem_iff b).mpr b.prop)

private theorem liftCoefficient_mem (h : IsTangentLift I J) (b : I) :
    (⟨(b : B), liftCoefficient h b⟩ : DualNumber B) ∈ J :=
  Classical.choose_spec ((h.exists_mem_iff b).mpr b.prop)

/-- Recover the tangent homomorphism by choosing the first-order coefficient
of a lift and taking its negative modulo `I`. -/
noncomputable def homOfLift (h : IsTangentLift I J) : I →ₗ[B] B ⧸ I where
  toFun b := -Ideal.Quotient.mk I (liftCoefficient h b)
  map_add' b b' := by
    have hcoeff := quotient_snd_eq h (liftCoefficient_mem h (b + b'))
      (J.add_mem (liftCoefficient_mem h b) (liftCoefficient_mem h b'))
    change -Ideal.Quotient.mk I (liftCoefficient h (b + b')) =
      -Ideal.Quotient.mk I (liftCoefficient h b) + -Ideal.Quotient.mk I (liftCoefficient h b')
    change Ideal.Quotient.mk I (liftCoefficient h (b + b')) =
      Ideal.Quotient.mk I (liftCoefficient h b + liftCoefficient h b') at hcoeff
    rw [hcoeff, map_add, neg_add]
  map_smul' a b := by
    have hm : (⟨a * (b : B), a * liftCoefficient h b⟩ : DualNumber B) ∈ J := by
      let v : DualNumber B := ⟨(b : B), liftCoefficient h b⟩
      have heq : ((inl a : DualNumber B) * v : DualNumber B) =
          (⟨a * (b : B), a * liftCoefficient h b⟩ : DualNumber B) := by
        apply TrivSqZeroExt.ext
        · rfl
        · change a * liftCoefficient h b + 0 * (b : B) = a * liftCoefficient h b
          rw [zero_mul, add_zero]
      rw [← heq]
      exact J.mul_mem_left (inl a) (liftCoefficient_mem h b)
    have hcoeff := quotient_snd_eq h (liftCoefficient_mem h (a • b)) hm
    change -Ideal.Quotient.mk I (liftCoefficient h (a • b)) =
      a • -Ideal.Quotient.mk I (liftCoefficient h b)
    rw [hcoeff, map_mul, ← mul_neg]
    rfl

theorem homOfLift_apply_of_mem (h : IsTangentLift I J) (b : I) {c : B}
    (hc : (⟨(b : B), c⟩ : DualNumber B) ∈ J) :
    homOfLift h b = -Ideal.Quotient.mk I c := by
  change -Ideal.Quotient.mk I (liftCoefficient h b) = _
  rw [quotient_snd_eq h (liftCoefficient_mem h b) hc]

theorem mem_iff_of_homOfLift (h : IsTangentLift I J) (v : DualNumber B) :
    v ∈ J ↔ ∃ hv : v.fst ∈ I, Ideal.Quotient.mk I v.snd = -homOfLift h ⟨v.fst, hv⟩ := by
  cases v with
  | mk b c =>
    constructor
    · intro hc
      have hb := (h.exists_mem_iff b).mp ⟨c, hc⟩
      refine ⟨hb, ?_⟩
      change Ideal.Quotient.mk I c = -homOfLift h ⟨b, hb⟩
      rw [homOfLift_apply_of_mem h ⟨b, hb⟩ hc, neg_neg]
    · rintro ⟨hb, hcoeff⟩
      let bI : I := ⟨b, hb⟩
      change Ideal.Quotient.mk I c = -homOfLift h bI at hcoeff
      change Ideal.Quotient.mk I c = -(-Ideal.Quotient.mk I (liftCoefficient h bI)) at hcoeff
      have hdiff : c - liftCoefficient h bI ∈ I :=
        Ideal.Quotient.eq.mp (by simpa only [neg_neg] using hcoeff)
      have hmem := J.add_mem (liftCoefficient_mem h bI) ((h.inr_mem_iff _).mpr hdiff)
      have heq : (⟨b, c⟩ : DualNumber B) =
          ⟨(bI : B), liftCoefficient h bI⟩ + inr (c - liftCoefficient h bI) := by
        apply TrivSqZeroExt.ext
        · change b = b + 0
          rw [add_zero]
        · change c = liftCoefficient h bI + (c - liftCoefficient h bI)
          rw [add_comm (liftCoefficient h bI), sub_add_cancel]
      rw [heq]
      exact hmem

@[simp] theorem idealOfHom_homOfLift (h : IsTangentLift I J) :
    idealOfHom I (homOfLift h) = J := by
  ext v
  exact (mem_iff_of_homOfLift h v).symm

@[simp] theorem homOfLift_idealOfHom (φ : I →ₗ[B] B ⧸ I) :
    homOfLift (IsTangentLift.idealOfHom I φ) = φ := by
  ext b
  let h := IsTangentLift.idealOfHom I φ
  have hmem := liftCoefficient_mem h b
  rcases hmem with ⟨_, hcoeff⟩
  change Ideal.Quotient.mk I (liftCoefficient h b) = -φ b at hcoeff
  change -Ideal.Quotient.mk I (liftCoefficient h b) = φ b
  rw [hcoeff, neg_neg]

/-- The first-order ideal lifts and the tangent homomorphisms are equivalent. -/
noncomputable def tangentLiftEquiv (I : Ideal B) :
    {J : Ideal (DualNumber B) // IsTangentLift I J} ≃ (I →ₗ[B] B ⧸ I) where
  toFun J := homOfLift J.prop
  invFun φ := ⟨idealOfHom I φ, IsTangentLift.idealOfHom I φ⟩
  left_inv J := Subtype.ext (idealOfHom_homOfLift J.prop)
  right_inv := homOfLift_idealOfHom

end QtSelection.Geometry
