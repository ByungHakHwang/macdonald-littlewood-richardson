import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Extension of closed points along an integral inclusion

Lying over and algebraic closedness extend a scalar-valued point from
an integral subalgebra to the whole algebra.
-/

noncomputable section

namespace QtSelection.LR.Horn

/-- A point valued in an algebraically closed field extends along an
injective integral inclusion of algebras over that field. -/
theorem exists_algHom_extension_of_integral {k A B : Type*}
    [Field k] [IsAlgClosed k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.IsIntegral A B] [FaithfulSMul A B] (f : A →ₐ[k] k) :
    ∃ g : B →ₐ[k] k, ∀ a, g (algebraMap A B a) = f a := by
  let I := RingHom.ker f.toRingHom
  have hSurj : Function.Surjective f := fun x ↦ ⟨algebraMap k A x, by simp⟩
  let _ : I.IsMaximal := RingHom.ker_isMaximal_of_surjective f.toRingHom hSurj
  obtain ⟨J, hJ, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) I
  let _ := hJ
  have hUnder : J.comap (algebraMap A B) = I := by
    let _ := hOver
    exact (J.over_def I).symm
  let Q := B ⧸ J
  let q := Ideal.Quotient.mkₐ k J
  have hAgree (a : A) : q (algebraMap A B a) = algebraMap k Q (f a) := by
    rw [← q.commutes, IsScalarTower.algebraMap_apply k A B]
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub]
    change Ideal.Quotient.mk J (algebraMap A B (a - algebraMap k A (f a))) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change a - algebraMap k A (f a) ∈ J.comap (algebraMap A B)
    rw [hUnder]
    change f (a - algebraMap k A (f a)) = 0
    simp
  have hCoeff : (algebraMap k Q).comp f.toRingHom = q.toRingHom.comp (algebraMap A B) :=
    RingHom.ext fun a ↦ (hAgree a).symm
  let _ : Algebra.IsIntegral k Q := ⟨by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J x
    obtain ⟨p, hp, hb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    refine ⟨p.map f.toRingHom, hp.map _, ?_⟩
    change (p.map f.toRingHom).eval₂ (algebraMap k Q) (q b) = 0
    rw [Polynomial.eval₂_map, hCoeff]
    calc
      _ = q (p.eval₂ (algebraMap A B) b) :=
        (Polynomial.hom_eval₂ p (algebraMap A B) q.toRingHom b).symm
      _ = 0 := by rw [hb, map_zero]⟩
  let e : k ≃ₐ[k] Q := AlgEquiv.ofBijective (Algebra.ofId k Q)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp q, fun a ↦ ?_⟩
  change e.symm (q (algebraMap A B a)) = f a
  rw [hAgree]
  exact e.symm_apply_apply (f a)

end QtSelection.LR.Horn
