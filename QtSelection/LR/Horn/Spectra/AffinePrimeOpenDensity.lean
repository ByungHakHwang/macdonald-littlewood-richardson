import QtSelection.LR.Horn.Spectra.AffineIntegralProjectionOpen
import QtSelection.LR.Horn.Spectra.PolynomialNonvanishing
import Mathlib.RingTheory.NoetherNormalization

/-!
# Ordinary density of principal opens in a prime affine zero locus

Noether normalization supplies an integral projection. A nonzero affine
function has a nonzero polynomial in the contraction of its principal ideal.
Lifts of nearby parameters avoiding that polynomial avoid the affine zero set.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

private theorem exists_integral_injective_normalizingAlgHom {σ : Type*} [Fintype σ]
    (I : Ideal (MvPolynomial σ ℂ)) (hI : I ≠ ⊤) :
    ∃ d : ℕ, ∃ g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] (MvPolynomial σ ℂ ⧸ I),
      Function.Injective g ∧ g.IsIntegral := by
  let e := MvPolynomial.renameEquiv ℂ (Fintype.equivFin σ).symm
  let J := I.map e.symm.toRingEquiv.toRingHom
  have hMap : I = J.map e.toRingEquiv.toRingHom := by
    have he : e.toRingEquiv.toRingHom.comp e.symm.toRingEquiv.toRingHom = RingHom.id _ :=
      RingHom.ext fun x ↦ e.apply_symm_apply x
    unfold J
    rw [Ideal.map_map, he, Ideal.map_id]
  have hJ : J ≠ ⊤ := fun h ↦ hI (by rw [hMap, h, Ideal.map_top])
  let E := Ideal.quotientEquivAlg J I e hMap
  obtain ⟨d, _, a, ha, hInt⟩ := exists_integral_inj_algHom_of_quotient J hJ
  exact ⟨d, E.toAlgHom.comp a, E.injective.comp ha,
    hInt.trans _ _ (RingHom.isIntegral_of_surjective _ E.surjective)⟩

/-- Removing the zero set of a polynomial outside a prime ideal leaves
an ordinary dense subset of the prime affine zero locus. -/
theorem closure_prime_zeroLocus_inter_eval_ne_zero {σ : Type*} [Fintype σ]
    (I : Ideal (MvPolynomial σ ℂ)) [I.IsPrime] (f : MvPolynomial σ ℂ) (hf : f ∉ I) :
    closure {x | x ∈ MvPolynomial.zeroLocus ℂ I ∧ MvPolynomial.eval x f ≠ 0} =
      MvPolynomial.zeroLocus ℂ I := by
  classical
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ hx ↦ hx.1) (isClosed_affinePolynomial_zeroLocus I)
  intro x₀ hx₀
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨d, a, ha, hIntegral⟩ :=
    exists_integral_injective_normalizingAlgHom I (inferInstance : I.IsPrime).ne_top
  let P := MvPolynomial (Fin d) ℂ
  let A := MvPolynomial σ ℂ ⧸ I
  let _ : Algebra P A := a.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ P A := IsScalarTower.of_algebraMap_eq fun x ↦ (a.commutes x).symm
  let _ : Algebra.IsIntegral P A := ⟨hIntegral⟩
  let _ : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr ha
  let q := Ideal.Quotient.mkₐ ℂ I
  choose B hB using fun j : Fin d ↦ Ideal.Quotient.mkₐ_surjective ℂ I (a (MvPolynomial.X j))
  let β (x : σ → ℂ) (j : Fin d) := MvPolynomial.eval x (B j)
  let J : Ideal A := Ideal.span {q f}
  have hJ : J ≠ ⊥ := by
    intro h
    have hMem : q f ∈ J := Ideal.subset_span (Set.mem_singleton (q f))
    rw [h, Ideal.mem_bot] at hMem
    exact hf (Ideal.Quotient.eq_zero_iff_mem.mp hMem)
  obtain ⟨p, hp, hp₀⟩ := (J.under P).ne_bot_iff.mp (Ideal.IsIntegral.under_ne_bot P hJ)
  have hDiv : q f ∣ algebraMap P A p := Ideal.mem_span_singleton.mp hp
  have hAvoid (x : σ → ℂ) (hx : x ∈ MvPolynomial.zeroLocus ℂ I)
      (hy : MvPolynomial.eval (β x) p ≠ 0) : MvPolynomial.eval x f ≠ 0 := by
    let g := affineAlgHomOfPoint I hx
    have hEval : MvPolynomial.aeval (β x) = g.comp (IsScalarTower.toAlgHom ℂ P A) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [MvPolynomial.aeval_X, AlgHom.comp_apply]
      change MvPolynomial.eval x (B j) = g (a (MvPolynomial.X j))
      rw [← hB j, affineAlgHomOfPoint_mk]
    intro hfZero
    obtain ⟨c, hc⟩ := hDiv
    apply hy
    change MvPolynomial.aeval (β x) p = 0
    rw [hEval, AlgHom.comp_apply]
    change g (algebraMap P A p) = 0
    rw [hc, map_mul, affineAlgHomOfPoint_mk, hfZero, zero_mul]
  have hNear := eventually_integral_affineProjection_lifts I B hB x₀ hx₀ U hU hxU
  obtain ⟨y, hy, x, hxU', hxV, hxy⟩ := (dense_eval_ne_zero hp₀).inter_nhds_nonempty hNear
  refine ⟨x, hxU', hxV, hAvoid x hxV ?_⟩
  change β x = y at hxy
  rw [hxy]
  exact hy

end QtSelection.LR.Horn
