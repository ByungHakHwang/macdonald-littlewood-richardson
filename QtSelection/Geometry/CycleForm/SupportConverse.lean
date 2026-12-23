import QtSelection.Geometry.CycleForm.BlockPencil
import QtSelection.Geometry.CycleForm.Support
import QtSelection.Geometry.DisjointUnion

/-!
# Recovering disjoint supports from characteristic cycles

A residue character gives a point in the characteristic cycle by applying
the character to the Cayley–Hamilton identity for a separating pencil. Over
an algebraically closed field, two finite plane subschemes are comaximal
exactly when their characteristic cycles have disjoint supports.
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype ι] [DecidableEq ι]

/-- The two coordinates of a character occur together in the cycle. -/
theorem mem_cyclePolynomial_of_algHom [Infinite K] (B : Module.Basis ι K A)
    (x y : A) {D : Multiset (K × K)} (h : formOfAlgebra B x y = cyclePolynomial D)
    (e : A →ₐ[K] K) : (e x, e y) ∈ D := by
  classical
  by_contra hp
  have hDisj : Disjoint ({(e x, e y)} : Multiset (K × K)) D :=
    Multiset.disjoint_left.mpr (by simpa using hp)
  obtain ⟨s, hsep⟩ := exists_separating_pencil hDisj
  have hzero := aeval_blockPolynomial_eq_zero_of_formOfAlgebra_eq B x y s h
  have hroot : (blockPolynomial D s).eval (pencilValue s (e x, e y)) = 0 := by
    rw [← Polynomial.coe_aeval_eq_eval]
    unfold pencilValue
    change Polynomial.aeval (e x + s * e y) (blockPolynomial D s) = 0
    rw [← smul_eq_mul, ← map_smul, ← map_add, Polynomial.aeval_algHom_apply, hzero, map_zero]
  obtain ⟨q, hq, heq⟩ := (eval_blockPolynomial_eq_zero_iff D s _).mp hroot
  exact hsep (e x, e y) (by simp) q hq heq.symm

end QtSelection.Geometry.CycleForm

namespace QtSelection.Geometry.MonomialChart

open MvPolynomial QuadraticChart CycleForm

variable {K ι κ : Type*} [Field K] [IsAlgClosed K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Over an algebraically closed field, the defining ideals of two finite
plane subschemes are comaximal exactly when their cycles have disjoint supports. -/
theorem isCoprime_iff_disjoint_cycles (I J : Ideal (Plane (R := K)))
    (B : Module.Basis ι K (Plane (R := K) ⧸ I))
    (E : Module.Basis κ K (Plane (R := K) ⧸ J))
    {D₁ D₂ : Multiset (K × K)}
    (h₁ : formOfAlgebra B (Ideal.Quotient.mk I (X .x)) (Ideal.Quotient.mk I (X .y)) =
      cyclePolynomial D₁)
    (h₂ : formOfAlgebra E (Ideal.Quotient.mk J (X .x)) (Ideal.Quotient.mk J (X .y)) =
      cyclePolynomial D₂) : IsCoprime I J ↔ Disjoint D₁ D₂ := by
  constructor
  · intro hIJ
    apply Multiset.disjoint_left.mpr
    intro p hp₁ hp₂
    obtain ⟨a, ha, b, hb, hab⟩ := hIJ.exists
    let ev : Plane (R := K) →+* K :=
      eval (fun | PlaneVar.x => p.1 | PlaneVar.y => p.2)
    have ha₀ : ev a = 0 := eval_eq_zero_of_mem_cyclePolynomial I B h₁ hp₁ ha
    have hb₀ : ev b = 0 := eval_eq_zero_of_mem_cyclePolynomial J E h₂ hp₂ hb
    have hEval := congrArg ev hab
    rw [map_add, ha₀, hb₀, add_zero, map_one] at hEval
    exact zero_ne_one hEval
  · intro hDisj
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hProper
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (I ⊔ J) hProper
    let : M.IsMaximal := hM
    let : Field (Plane (R := K) ⧸ M) := Ideal.Quotient.field _
    let : Module.Finite K (Plane (R := K) ⧸ I) := Module.Finite.of_basis B
    let hIM : I ≤ M := le_sup_left.trans hle
    let hJM : J ≤ M := le_sup_right.trans hle
    let : Module.Finite K (Plane (R := K) ⧸ M) := Module.Finite.of_surjective
      (Ideal.Quotient.factorₐ K hIM).toLinearMap (Ideal.Quotient.factor_surjective hIM)
    let e : K ≃ₐ[K] Plane (R := K) ⧸ M := AlgEquiv.ofBijective (Algebra.ofId K _)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let χ₁ := e.symm.toAlgHom.comp (Ideal.Quotient.factorₐ K hIM)
    let χ₂ := e.symm.toAlgHom.comp (Ideal.Quotient.factorₐ K hJM)
    let p := (e.symm (Ideal.Quotient.mk M (X .x)), e.symm (Ideal.Quotient.mk M (X .y)))
    have hp₁ : p ∈ D₁ := mem_cyclePolynomial_of_algHom B _ _ h₁ χ₁
    have hp₂ : p ∈ D₂ := mem_cyclePolynomial_of_algHom E _ _ h₂ χ₂
    exact Multiset.disjoint_left.mp hDisj hp₁ hp₂

end QtSelection.Geometry.MonomialChart
