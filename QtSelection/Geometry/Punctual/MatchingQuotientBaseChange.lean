import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ordered relations under a coefficient quotient
-/

namespace QtSelection.Geometry.Punctual

variable {R P A C : Type*} [CommRing R] [CommRing P] [CommRing A] [CommRing C]
variable [Algebra R P] [Algebra R A] [Algebra R C]

/-- A coefficient quotient of a matching ideal is the matching ideal of the
quotient presentations. The output presentation is surjective. -/
theorem matchingIdeal_map_coefficientQuotient (left : P →ₐ[R] A) (right : P →ₐ[R] C)
    (hs : Function.Surjective right) (I : Ideal R)
    (left' : (P ⧸ I.map (algebraMap R P)) →+* (A ⧸ I.map (algebraMap R A)))
    (right' : (P ⧸ I.map (algebraMap R P)) →+* (C ⧸ I.map (algebraMap R C)))
    (hLeft : left'.comp (Ideal.Quotient.mk (I.map (algebraMap R P))) =
      (Ideal.Quotient.mk (I.map (algebraMap R A))).comp left.toRingHom)
    (hRight : right'.comp (Ideal.Quotient.mk (I.map (algebraMap R P))) =
      (Ideal.Quotient.mk (I.map (algebraMap R C))).comp right.toRingHom) :
    ((RingHom.ker right.toRingHom).map left.toRingHom).map (Ideal.Quotient.mk (I.map (algebraMap R A))) =
      (RingHom.ker right').map left' := by
  let J := I.map (algebraMap R P)
  let q := Ideal.Quotient.mk J
  have hImage : J.map right.toRingHom = I.map (algebraMap R C) := by
    rw [Ideal.map_map]
    exact congrArg (fun f : R →+* C ↦ I.map f) (AlgHom.comp_algebraMap right)
  have hKer : RingHom.ker right' = (RingHom.ker right.toRingHom).map q := by
    calc
      _ = ((RingHom.ker right').comap q).map q :=
        (Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective _).symm
      _ = ((J.map right.toRingHom).comap right.toRingHom).map q := by
        rw [RingHom.comap_ker, hRight, ← RingHom.comap_ker, Ideal.mk_ker, hImage]
      _ = _ := by
        rw [Ideal.comap_map_of_surjective right.toRingHom hs, ← RingHom.ker_eq_comap_bot, Ideal.map_sup,
          Ideal.map_quotient_self, bot_sup_eq]
  rw [Ideal.map_map, ← hLeft, ← Ideal.map_map, ← hKer]

end QtSelection.Geometry.Punctual
