import QtSelection.LR.Horn.Spectra.IntegralClosedPointExtension
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Prescribing a scalar value by the specialized minimal polynomial

A root after specialization determines a point on the algebra generated
by the selected element, and then lifts to the whole integral algebra.
-/

noncomputable section

namespace QtSelection.LR.Horn

open Polynomial

/-- Over an integrally closed base, every scalar root of the specialized
minimal polynomial of an element extends to a closed point of the integral
algebra with the prescribed value. -/
theorem exists_algHom_extension_of_minpoly_eval₂_eq_zero {k P A : Type*}
    [Field k] [IsAlgClosed k] [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [CommRing A] [IsDomain A] [Algebra k P] [Algebra k A] [Algebra P A] [IsScalarTower k P A]
    [Algebra.IsIntegral P A] [FaithfulSMul P A]
    (f : P →ₐ[k] k) (u : A) (t : k) (ht : (minpoly P u).eval₂ f.toRingHom t = 0) :
    ∃ g : A →ₐ[k] k, (∀ a, g (algebraMap P A a) = f a) ∧ g u = t := by
  let a : P[X] →ₐ[k] A := (Polynomial.aeval u).restrictScalars k
  let B := a.range
  let r : P[X] →ₐ[k] B := a.rangeRestrict
  let φ : P[X] →ₐ[k] k :=
    { toRingHom := Polynomial.eval₂RingHom f.toRingHom t
      commutes' := fun x ↦ by
        change (Polynomial.C (algebraMap k P x)).eval₂ f.toRingHom t = _
        rw [Polynomial.eval₂_C]
        exact f.commutes x }
  have hr : Function.Surjective r := a.rangeRestrict_surjective
  let _ : Module.IsTorsionFree P A := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  have hKer : RingHom.ker r.toRingHom ≤ RingHom.ker φ.toRingHom := by
    intro q hq
    have ha : Polynomial.aeval u q = 0 := congrArg Subtype.val hq
    have hu : IsIntegral P u := Algebra.IsIntegral.isIntegral u
    obtain ⟨v, hv⟩ := minpoly.isIntegrallyClosed_dvd hu ha
    change φ q = 0
    rw [hv, map_mul]
    change (minpoly P u).eval₂ f.toRingHom t * φ v = 0
    rw [ht, zero_mul]
  let ψ : B →ₐ[k] k := AlgHom.liftOfSurjective r hr φ hKer
  have hψ (q : P[X]) : ψ (r q) = φ q := AlgHom.liftOfSurjective_apply r hr φ hKer q
  have hrIncl (q : P[X]) : algebraMap B A (r q) = Polynomial.aeval u q := rfl
  let c : P →+* B := r.toRingHom.comp Polynomial.C
  have hc : (algebraMap B A).comp c = algebraMap P A := by
    apply RingHom.ext
    intro x
    exact (hrIncl (Polynomial.C x)).trans (Polynomial.aeval_C u x)
  let _ : Algebra.IsIntegral B A := ⟨fun x ↦ by
    obtain ⟨q, hq, hx⟩ := Algebra.IsIntegral.isIntegral (R := P) x
    refine ⟨q.map c, hq.map _, ?_⟩
    change (q.map c).eval₂ (algebraMap B A) x = 0
    rwa [Polynomial.eval₂_map, hc]⟩
  obtain ⟨g, hg⟩ := exists_algHom_extension_of_integral (B := A) ψ
  refine ⟨g, fun x ↦ ?_, ?_⟩
  · calc
      g (algebraMap P A x) = g (algebraMap B A (r (Polynomial.C x))) :=
        congrArg g ((hrIncl (Polynomial.C x)).trans (Polynomial.aeval_C u x)).symm
      _ = ψ (r (Polynomial.C x)) := hg _
      _ = φ (Polynomial.C x) := hψ _
      _ = f x := Polynomial.eval₂_C _ _
  · calc
      g u = g (algebraMap B A (r Polynomial.X)) :=
        congrArg g ((hrIncl Polynomial.X).trans (Polynomial.aeval_X u)).symm
      _ = ψ (r Polynomial.X) := hg _
      _ = φ Polynomial.X := hψ _
      _ = t := Polynomial.eval₂_X _ _

end QtSelection.LR.Horn
