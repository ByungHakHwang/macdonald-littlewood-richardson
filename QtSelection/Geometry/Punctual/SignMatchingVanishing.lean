import QtSelection.Geometry.SignIdeal
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Projective

/-!
# The vanishing of ordered relations detected by the sign line
-/

namespace QtSelection.Geometry.SignIdeal

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A perfect sign functional on a finite projective algebra detects when
the entire ordered ideal vanishes over a coefficient quotient. -/
theorem projectedIdeal_le_iff_le_map_of_finiteProjective [Module.Finite R A] [Module.Projective R A]
    {p : A →ₗ[R] R}
    (hp : IsPerfect p) (K : Ideal A) (I : Ideal R) :
    projectedIdeal p K ≤ I ↔ K ≤ I.map (algebraMap R A) := by
  constructor
  · intro h a ha
    obtain ⟨d, g, f, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R A
    let B := Pi.basisFun R (Fin d)
    have hsplit : g (f a) = a := DFunLike.congr_fun hfg a
    rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map I,
      ← hsplit, ← B.sum_repr (f a), map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    obtain ⟨b, hb⟩ := hp ((B.coord i).comp f)
    have hrepr : B.repr (f a) i = p (a * b) := by
      rw [hb, LinearMap.comp_apply, Module.Basis.coord_apply]
    exact Submodule.smul_mem_smul (hrepr.symm ▸ h (mem_projectedIdeal p (K.mul_mem_right b ha)))
      (Submodule.mem_top : g (B i) ∈ (⊤ : Submodule R A))
  · intro h
    have hLinear : I • (⊤ : Submodule R A) ≤ Submodule.comap p (I : Submodule R R) := by
      apply Submodule.smul_le.mpr
      intro r hr b _
      change p (r • b) ∈ I
      rw [map_smul, smul_eq_mul]
      exact I.mul_mem_right _ hr
    apply Ideal.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    have hj := h ha
    rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map I] at hj
    exact hLinear hj

/-- The projected sign ideal vanishes in a coefficient quotient exactly
when the whole ordered ideal vanishes after the same change of coefficients. -/
theorem map_projectedIdeal_quotient_eq_bot_iff_of_finiteProjective
    [Module.Finite R A] [Module.Projective R A] {p : A →ₗ[R] R}
    (hp : IsPerfect p) (K : Ideal A) (I : Ideal R) :
    (projectedIdeal p K).map (Ideal.Quotient.mk I) = ⊥ ↔
      K.map (Ideal.Quotient.mk (I.map (algebraMap R A))) = ⊥ := by
  simpa only [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] using
    projectedIdeal_le_iff_le_map_of_finiteProjective hp K I

end QtSelection.Geometry.SignIdeal
