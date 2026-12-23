import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Affine tests for the infinitesimal criterion for étale morphisms

The ring-theoretic criterion on an affine chart follows from unique
lifting across square-zero thickenings of arbitrary affine test schemes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

universe u

private theorem specQuotient_surjective_of_sqZero {B : Type u} [CommRing B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) :
    Function.Surjective (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  intro p
  change PrimeSpectrum B at p
  change p ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus]
  intro x hx
  have hx2 : x * x ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hx
  rw [hI, Ideal.mem_bot] at hx2
  exact p.isPrime.mem_of_pow_mem 2 (by rw [pow_two, hx2]; exact p.asIdeal.zero_mem)

/-- A locally finitely presented scheme morphism admitting unique lifts
against affine square-zero thickenings is étale. -/
theorem etale_of_affine_squareZero_lifting {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f]
    (hLift : ∀ {B : Type u} [CommRing B] (I : Ideal B), I ^ 2 = ⊥ →
      ∀ (b : Spec (CommRingCat.of B) ⟶ Y) (a : Spec (CommRingCat.of (B ⧸ I)) ⟶ X),
      a ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ b →
      ∃! c : Spec (CommRingCat.of B) ⟶ X,
        c ≫ f = b ∧ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ c = a) :
    Etale f := by
  constructor
  intro U hU V hV hUV
  let R := Γ(Y, U)
  let A := Γ(X, V)
  let ρ := f.appLE U V hUV
  let : Algebra R A := ρ.hom.toAlgebra
  let : Algebra.FinitePresentation R A := (f.finitePresentation_appLE hU hV hUV)
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, inferInstance⟩
  intro B _ _ I hI
  apply (Function.bijective_iff_existsUnique _).mpr
  intro q
  let r : Spec (CommRingCat.of B) ⟶ Spec R := Spec.algebraMap R B
  let i : Spec (CommRingCat.of (B ⧸ I)) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let b := r ≫ hU.fromSpec
  let a := Spec.map (CommRingCat.ofHom q.toRingHom) ≫ hV.fromSpec
  have hChart : Spec.map ρ ≫ hU.fromSpec = hV.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hUV
  have hSquare : a ≫ f = i ≫ b := by
    dsimp only [a, b, r, i]
    rw [Category.assoc, ← hChart, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    apply congrArg (fun h ↦ Spec.map h ≫ hU.fromSpec)
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change q (algebraMap R A x) = Ideal.Quotient.mk I (algebraMap R B x)
    exact q.commutes x
  obtain ⟨c, hc, hUnique⟩ := hLift I hI b a hSquare
  have hRange : Set.range c ⊆ Set.range hV.fromSpec := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := specQuotient_surjective_of_sqZero I hI x
    rw [← Scheme.Hom.comp_apply, hc.2]
    exact ⟨Spec.map (CommRingCat.ofHom q.toRingHom) y, rfl⟩
  let c' := IsOpenImmersion.lift hV.fromSpec c hRange
  let ψ := Spec.preimage c'
  have hψ : Spec.map ψ ≫ hV.fromSpec = c := by
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  have hComm : ρ ≫ ψ = CommRingCat.ofHom (algebraMap R B) := by
    apply Spec.map_injective
    rw [← cancel_mono hU.fromSpec, Spec.map_comp, Category.assoc, hChart,
      ← Category.assoc, hψ, hc.1]
  let ψₐ : A →ₐ[R] B := ⟨ψ.hom, fun x ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hComm) x⟩
  have hReduce : (Ideal.Quotient.mkₐ R I).comp ψₐ = q := by
    have H : CommRingCat.ofHom q.toRingHom = ψ ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) := by
      apply Spec.map_injective
      rw [← cancel_mono hV.fromSpec, Spec.map_comp, Category.assoc, hψ]
      exact hc.2.symm
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom H.symm) x
  refine ⟨ψₐ, hReduce, ?_⟩
  intro χ hχ
  let χ' := Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ hV.fromSpec
  have hχ₁ : χ' ≫ f = b := by
    dsimp only [χ', b, r]
    rw [Category.assoc, ← hChart, ← Spec.map_comp_assoc]
    apply congrArg (fun h ↦ Spec.map h ≫ hU.fromSpec)
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact χ.commutes x
  have hχ₂ : i ≫ χ' = a := by
    dsimp only [i, χ', a]
    rw [← Spec.map_comp_assoc]
    apply congrArg (fun h ↦ Spec.map h ≫ hV.fromSpec)
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact DFunLike.congr_fun hχ x
  have hχ' := hUnique χ' ⟨hχ₁, hχ₂⟩
  apply AlgHom.ext
  intro x
  have H : CommRingCat.ofHom χ.toRingHom = ψ := by
    apply Spec.map_injective
    rw [← cancel_mono hV.fromSpec, hψ]
    exact hχ'
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom H) x

end QtSelection.Geometry.HamiltonianFlow
