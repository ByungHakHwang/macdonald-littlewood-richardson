import QtSelection.Algebra.PrimeStalkProduct
import Mathlib.RingTheory.Smooth.IntegralClosure

/-!
# Domain local rings of smooth algebras

An étale algebra over a normal domain embeds into its generic fibre, which
is a finite product of fields. Smooth base change for integral closure
lifts the coordinate idempotents of that product. Each prime stalk then
embeds into the field selected by its coordinate idempotent.
-/

open scoped TensorProduct

namespace QtSelection

private theorem integral_of_mul_self_eq {A C : Type*} [CommRing A] [CommRing C]
    [Algebra A C] (z : C) (h : z * z = z) : IsIntegral A z := by
  refine ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1),
    Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
  simp [mul_sub, h]

private theorem genericFibre_integral_lifts (A B : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [Algebra A B] [Algebra.Smooth A B]
    {x : B ⊗[A] FractionRing A} (hx : IsIntegral B x) :
    ∃ b : B, b ⊗ₜ[A] (1 : FractionRing A) = x := by
  let F := FractionRing A
  let j : B →ₐ[A] B ⊗[A] F := Algebra.TensorProduct.includeLeft
  let g : B ⊗[A] integralClosure A F →ₐ[A] B ⊗[A] F :=
    Algebra.TensorProduct.map (AlgHom.id A B) (integralClosure A F).val
  have hG (y : B ⊗[A] integralClosure A F) : ∃ b, j b = g y := by
    induction y using TensorProduct.inductionOn with
    | tmul b z =>
      have hmem : (z : F) ∈ (⊥ : Subalgebra A F) := by
        rw [← IsIntegrallyClosed.integralClosure_eq_bot A F]
        exact z.prop
      obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hmem
      refine ⟨a • b, ?_⟩
      change (a • b) ⊗ₜ[A] (1 : F) = b ⊗ₜ[A] (z : F)
      rw [TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, ha]
    | add y z hy hz =>
      obtain ⟨b, hb⟩ := hy
      obtain ⟨c, hc⟩ := hz
      exact ⟨b + c, by rw [map_add, map_add, hb, hc]⟩
  obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := B) (B := F)).2 ⟨x, hx⟩
  obtain ⟨b, hb⟩ := hG y
  exact ⟨b, hb.trans (congrArg Subtype.val hy)⟩

/-- A prime stalk of an étale algebra over an integrally closed domain is a domain. -/
theorem isDomain_atPrime_of_etale (A : Type*) {B : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (p : Ideal B) [p.IsPrime] : IsDomain (Localization.AtPrime p) := by
  classical
  let F := FractionRing A
  let G := F ⊗[A] B
  let _ : Algebra.Etale F G := inferInstance
  obtain ⟨ι, hFin, C, hField, hAlg, e, _⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod F G).mp inferInstance
  let _ : Finite ι := hFin
  let _ : ∀ i, Field (C i) := hField
  let _ : ∀ i, Algebra F (C i) := hAlg
  let _ : Fintype ι := Fintype.ofFinite ι
  let t : B ⊗[A] F ≃+* ∀ i, C i :=
    (Algebra.TensorProduct.comm A B F).toRingEquiv.trans e.toRingEquiv
  let j : B →ₐ[A] B ⊗[A] F := Algebra.TensorProduct.includeLeft
  let g : B →+* ∀ i, C i := t.toRingHom.comp j.toRingHom
  have hRight : Function.Injective (Algebra.TensorProduct.includeRight (R := A) (A := F) (B := B)) :=
    Module.Flat.tensorProduct_mk_injective (R := A) (S := F) (M := B)
  have hInj : Function.Injective g := by
    intro b c hbc
    apply hRight
    apply e.injective
    exact hbc
  apply isDomain_atPrime_of_lifted_coordinate_idempotents g hInj ?_ p
  intro i
  let z := t.symm (Pi.single i (1 : C i))
  have hIdem : z * z = z := by
    apply t.injective
    rw [map_mul, t.apply_symm_apply]
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hji]
  obtain ⟨b, hb⟩ := genericFibre_integral_lifts A B (integral_of_mul_self_eq (A := B) z hIdem)
  exact ⟨b, (congrArg t hb).trans (t.apply_symm_apply _)⟩

/-- A prime stalk of a standard smooth algebra over a field is a domain. -/
theorem isDomain_atPrime_of_isStandardSmooth (K : Type*) {B : Type*} [Field K]
    [CommRing B] [Algebra K B] [Algebra.IsStandardSmooth K B]
    (p : Ideal B) [p.IsPrime] : IsDomain (Localization.AtPrime p) := by
  have hSmooth : (algebraMap K B).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr inferInstance
  obtain ⟨n, g, _, hEtale⟩ := hSmooth.exists_etale_mvPolynomial
  let P := MvPolynomial (Fin n) K
  let _ : Algebra P B := g.toAlgebra
  let _ : Algebra.Etale P B := hEtale
  exact isDomain_atPrime_of_etale P p

section SmoothAt

variable {B : Type*} [CommRing B]

private theorem powers_disjoint_prime_of_notMem (p : Ideal B) [p.IsPrime] {s : B} (hs : s ∉ p) :
    Disjoint (Submonoid.powers s : Set B) (p : Set B) := by
  rw [Set.disjoint_left]
  intro a ha hap
  obtain ⟨n, rfl⟩ := ha
  exact hs (‹p.IsPrime›.mem_of_pow_mem n hap)

/-- Extending a prime to a principal localization is prime when the
localized element is outside that prime. -/
private theorem isPrime_map_away (p : Ideal B) [p.IsPrime] {s : B} (hs : s ∉ p) :
    (p.map (algebraMap B (Localization.Away s))).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) (Localization.Away s) p
    inferInstance (powers_disjoint_prime_of_notMem p hs)

private noncomputable def atPrimeEquivOfComap (M : Submonoid B)
    (q : Ideal (Localization M)) [q.IsPrime] (p : Ideal B) [p.IsPrime]
    (hq : q.comap (algebraMap B (Localization M)) = p) :
    Localization.AtPrime p ≃ₐ[B] Localization.AtPrime q := by
  subst p
  exact IsLocalization.localizationLocalizationAtPrimeIsoLocalization M q

/-- A principal localization away from a prime does not change its local ring. -/
private noncomputable def atPrimeEquivAway (p : Ideal B) [p.IsPrime] {s : B} (hs : s ∉ p) :
    let q := p.map (algebraMap B (Localization.Away s))
    letI : q.IsPrime := isPrime_map_away p hs
    Localization.AtPrime p ≃ₐ[B] Localization.AtPrime q := by
  let q := p.map (algebraMap B (Localization.Away s))
  letI : q.IsPrime := isPrime_map_away p hs
  exact atPrimeEquivOfComap (Submonoid.powers s) q p
    (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) (Localization.Away s)
      ‹p.IsPrime› (powers_disjoint_prime_of_notMem p hs))

/-- In a finitely presented algebra over a field, the stalk at a smooth
point is an integral domain. -/
theorem isDomain_atPrime_of_isSmoothAt (K : Type*) [Field K] [Algebra K B]
    [Algebra.FinitePresentation K B] (p : Ideal B) [p.IsPrime] [Algebra.IsSmoothAt K p] :
    IsDomain (Localization.AtPrime p) := by
  obtain ⟨s, hs, hStd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth K p
  let q := p.map (algebraMap B (Localization.Away s))
  let _ : q.IsPrime := isPrime_map_away p hs
  let _ : Algebra.IsStandardSmooth K (Localization.Away s) := hStd
  let _ : IsDomain (Localization.AtPrime q) := isDomain_atPrime_of_isStandardSmooth K q
  let e := atPrimeEquivAway p hs
  exact e.injective.isDomain e

/-- Every prime stalk of a smooth algebra over a field is an integral domain. -/
theorem isDomain_atPrime_of_smooth (K : Type*) [Field K] [Algebra K B] [Algebra.Smooth K B]
    (p : Ideal B) [p.IsPrime] : IsDomain (Localization.AtPrime p) :=
  isDomain_atPrime_of_isSmoothAt K p

end SmoothAt

end QtSelection
