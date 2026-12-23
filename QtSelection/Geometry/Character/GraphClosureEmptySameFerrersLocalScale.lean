import QtSelection.Geometry.Character.GraphClosureEmptySameFerrersTorus
import QtSelection.Geometry.Character.PointConormalLocalization

/-!
# The simultaneous torus action on the localized affine diagonal
-/

noncomputable section

open Algebra.TensorProduct
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option maxHeartbeats 1200000

section PrimeLocalization

variable {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]

private theorem primeCompl_map_eq (σ : A ≃ₐ[K] A) (p : Ideal A) [p.IsPrime]
    (h : p.comap σ.toRingHom = p) : p.primeCompl.map σ = p.primeCompl := by
  have H := σ.toRingEquiv.map_primeCompl_comap_eq p
  change (p.comap σ.toRingHom).primeCompl.map σ = p.primeCompl at H
  simpa only [h] using H

/-- An algebra automorphism fixing a prime induces an automorphism of its localization. -/
def primeLocalizationAlgEquiv (σ : A ≃ₐ[K] A) (p : Ideal A) [p.IsPrime]
    (h : p.comap σ.toRingHom = p) : Localization.AtPrime p ≃ₐ[K] Localization.AtPrime p :=
  IsLocalization.algEquivOfAlgEquiv _ _ σ (primeCompl_map_eq σ p h)

@[simp] theorem primeLocalizationAlgEquiv_algebraMap (σ : A ≃ₐ[K] A)
    (p : Ideal A) [p.IsPrime] (h : p.comap σ.toRingHom = p) (x : A) :
    primeLocalizationAlgEquiv σ p h (algebraMap A (Localization.AtPrime p) x) =
      algebraMap A (Localization.AtPrime p) (σ x) :=
  IsLocalization.algEquivOfAlgEquiv_eq _ x

end PrimeLocalization

section DiagonalLocalization

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

private theorem comap_of_equivariant_algHom
    (f : A →ₐ[K] B) (q : Ideal B) (σ : A ≃ₐ[K] A) (τ : B ≃ₐ[K] B)
    (h : f.comp σ.toAlgHom = τ.toAlgHom.comp f) (hq : q.comap τ.toRingHom = q) :
    (q.comap f.toRingHom).comap σ.toRingHom = q.comap f.toRingHom := by
  apply Ideal.ext
  intro x
  change f (σ x) ∈ q ↔ f x ∈ q
  have hx : f (σ x) = τ (f x) := AlgHom.congr_fun h x
  rw [hx]
  change f x ∈ q.comap τ.toRingHom ↔ f x ∈ q
  rw [hq]

private theorem closedImmersionLocalAlgHom_comp_localization
    (f : A →ₐ[K] B) (q : Ideal B) [q.IsPrime]
    (σ : A ≃ₐ[K] A) (τ : B ≃ₐ[K] B) (h : f.comp σ.toAlgHom = τ.toAlgHom.comp f)
    (hq : q.comap τ.toRingHom = q) :
    (closedImmersionLocalAlgHom f q).comp
      (primeLocalizationAlgEquiv σ (q.comap f.toRingHom)
        (comap_of_equivariant_algHom f q σ τ h hq)).toAlgHom =
    (primeLocalizationAlgEquiv τ q hq).toAlgHom.comp (closedImmersionLocalAlgHom f q) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (q.comap f.toRingHom).primeCompl
  apply RingHom.ext
  intro x
  change closedImmersionLocalAlgHom f q
      (primeLocalizationAlgEquiv σ _ (comap_of_equivariant_algHom f q σ τ h hq)
        (algebraMap A _ x)) =
    primeLocalizationAlgEquiv τ q hq (closedImmersionLocalAlgHom f q (algebraMap A _ x))
  rw [primeLocalizationAlgEquiv_algebraMap, closedImmersionLocalAlgHom_algebraMap,
    closedImmersionLocalAlgHom_algebraMap, primeLocalizationAlgEquiv_algebraMap]
  exact congrArg (algebraMap B (Localization.AtPrime q)) (AlgHom.congr_fun h x)

private theorem rationalPointAtPrime_comp_localization (e : B →ₐ[K] K)
    (q : Ideal B) [q.IsPrime] (h : q = RingHom.ker e.toRingHom)
    (τ : B ≃ₐ[K] B) (he : e.comp τ.toAlgHom = e) (hq : q.comap τ.toRingHom = q) :
    (rationalPointAtPrime q e h).comp (primeLocalizationAlgEquiv τ q hq).toAlgHom =
      rationalPointAtPrime q e h := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext q.primeCompl
  apply RingHom.ext
  intro x
  change rationalPointAtPrime q e h
      (primeLocalizationAlgEquiv τ q hq (algebraMap B _ x)) =
    rationalPointAtPrime q e h (algebraMap B _ x)
  rw [primeLocalizationAlgEquiv_algebraMap, rationalPointAtPrime_algebraMap,
    rationalPointAtPrime_algebraMap]
  exact AlgHom.congr_fun he x

private theorem closedImmersionLocalAlgHom_preservesKernel
    (f : A →ₐ[K] B) (q : Ideal B) [q.IsPrime]
    (σ : A ≃ₐ[K] A) (τ : B ≃ₐ[K] B) (h : f.comp σ.toAlgHom = τ.toAlgHom.comp f)
    (hq : q.comap τ.toRingHom = q) (x : Localization.AtPrime (q.comap f.toRingHom)) :
    closedImmersionLocalAlgHom f q
      (primeLocalizationAlgEquiv σ _ (comap_of_equivariant_algHom f q σ τ h hq) x) = 0 ↔
    closedImmersionLocalAlgHom f q x = 0 := by
  let φ := closedImmersionLocalAlgHom f q
  let γ := primeLocalizationAlgEquiv τ q hq
  have hx := AlgHom.congr_fun (closedImmersionLocalAlgHom_comp_localization f q σ τ h hq) x
  constructor
  · intro hz
    exact γ.injective (hx.symm.trans (hz.trans γ.map_zero.symm))
  · intro hz
    exact hx.trans (hz ▸ γ.map_zero)

private theorem closedImmersionLocalAlgHom_fixesPoint
    (f : A →ₐ[K] B) (q : Ideal B) [q.IsPrime]
    (σ : A ≃ₐ[K] A) (τ : B ≃ₐ[K] B) (h : f.comp σ.toAlgHom = τ.toAlgHom.comp f)
    (hq : q.comap τ.toRingHom = q) (e : B →ₐ[K] K) (hqe : q = RingHom.ker e.toRingHom)
    (he : e.comp τ.toAlgHom = e) :
    ((rationalPointAtPrime q e hqe).comp (closedImmersionLocalAlgHom f q)).comp
        (primeLocalizationAlgEquiv σ _ (comap_of_equivariant_algHom f q σ τ h hq)).toAlgHom =
      (rationalPointAtPrime q e hqe).comp (closedImmersionLocalAlgHom f q) := by
  rw [AlgHom.comp_assoc, closedImmersionLocalAlgHom_comp_localization f q σ τ h hq,
    ← AlgHom.comp_assoc, rationalPointAtPrime_comp_localization e q hqe τ he hq]

end DiagonalLocalization

section SameFerrers

open MonomialChart.Atlas MonomialChart.Representable

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (a b : Kˣ)

local notation "A" => CoordinateRing K (ferrersWords D)
local notation "R" => A ⊗[K] A
local notation "μ" => (lmul' K : R →ₐ[K] A)
local notation "σ" => chartScaleEquiv (w := ferrersWords D) a b
local notation "τ" => emptyInputSameFerrersPairScale K D a b

variable (e : CoordinateRing K (ferrersWords D) →ₐ[K] K)
variable (he : e.comp (chartScaleEquiv (w := ferrersWords D) a b).toAlgHom = e)

local notation "q" => RingHom.ker (AlgHom.toRingHom e)
local notation "p" => (Ideal.comap (AlgHom.toRingHom (μ)) (q) : Ideal R)
local notation "S" => Localization.AtPrime («R» := R) (p)

local instance : (q).IsPrime := RingHom.ker_isPrime e.toRingHom

private theorem comap_ker_of_fixesPoint {B : Type u} [CommRing B] [Algebra K B]
    (ε : B →ₐ[K] K) (s : B ≃ₐ[K] B) (hs : ε.comp s.toAlgHom = ε) :
    (RingHom.ker ε.toRingHom).comap s.toRingHom = RingHom.ker ε.toRingHom :=
  (RingHom.comap_ker _ _).trans (congrArg (fun g : B →ₐ[K] K ↦ RingHom.ker g.toRingHom) hs)

include he in
/-- The pair action fixes the prime of the rational point on the diagonal. -/
theorem emptyInputSameFerrersPairScale_comap :
    (p).comap (τ).toRingHom = p := by
  apply Ideal.ext
  intro x
  change ((e.comp (μ)).comp (τ).toAlgHom) x = 0 ↔ (e.comp (μ)) x = 0
  exact iff_of_eq (congrArg (fun y : K ↦ y = 0)
    (AlgHom.congr_fun (emptyInputSameFerrersPairScale_fixesDiagonalPoint K D a b e he) x))

/-- The simultaneous torus action on the pair local ring at a rational diagonal point. -/
abbrev emptyInputSameFerrersPairLocalScale : (S) ≃ₐ[K] (S) :=
  primeLocalizationAlgEquiv (K := K) («A» := R) (τ) (p)
    (by exact emptyInputSameFerrersPairScale_comap K D a b e he)

include he in
/-- The localized pair action agrees with the affine action on elements of the chart ring. -/
abbrev emptyInputSameFerrersPairLocalScale_algebraMap (x : R) :=
  primeLocalizationAlgEquiv_algebraMap («A» := R) (τ) (p)
    (by exact emptyInputSameFerrersPairScale_comap K D a b e he) x

include he in
/-- The localized simultaneous torus action preserves the defining ideal of the diagonal. -/
abbrev emptyInputSameFerrersPairLocalScale_preservesKernel :=
  closedImmersionLocalAlgHom_preservesKernel («A» := R) (B := A) (μ) (q) (τ) (σ)
    (emptyInputSameFerrersPairScale_multiplication K D a b)
    (comap_ker_of_fixesPoint K (B := A) e (σ) he)

include he in
/-- The localized simultaneous action fixes the diagonal rational evaluation on the pair ring. -/
abbrev emptyInputSameFerrersPairLocalScale_fixesPoint :=
  closedImmersionLocalAlgHom_fixesPoint («A» := R) (B := A) (μ) (q) (τ) (σ)
    (emptyInputSameFerrersPairScale_multiplication K D a b)
    (comap_ker_of_fixesPoint K (B := A) e (σ) he) e rfl he

end SameFerrers

end QtSelection.Geometry.Character
