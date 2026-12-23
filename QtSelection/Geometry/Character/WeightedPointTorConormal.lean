import QtSelection.Geometry.Character.ActualGraphWeightedEuler
import QtSelection.Geometry.Character.PointConormalLocalization

/-!
# Point Tor character of a weighted cyclic quotient

Regular generators compute the point Tor of a cyclic module. The
eigenvalues on the intrinsic conormal fibre determine its Euler trace.
-/

noncomputable section

open CategoryTheory RingTheory.Sequence

namespace QtSelection.Geometry.Character

open Koszul Replication

universe u v

variable {K R B : Type u} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

/-- An eigenvector generating the cyclic module multiplies the intrinsic
conormal Euler product by its eigenvalue. Every truncation of length at
least that of the regular sequence gives the same character. -/
theorem pointTorSemilinearEulerTrace_eq_weight_mul_kernelConormalProd
    (f : R →ₐ[K] B) (e : B →ₐ[K] K) (σ : R ≃ₐ[K] R)
    (hp : (e.comp f).comp σ.toAlgHom = e.comp f) (hi : ∀ x, f (σ x) = 0 ↔ f x = 0)
    {r : ℕ} (a : Fin r → R) (ha : IsWeaklyRegular R (List.ofFn a))
    (hSpan : Ideal.span (Set.range (finEquations a)) = RingHom.ker f.toRingHom)
    {M : ModuleCat.{u} R} (g : M ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj M)
    (i : M ≅ ModuleCat.of R (R ⧸ RingHom.ker f.toRingHom)) (weight : K)
    (hOne : (i.inv ≫ g ≫ (ModuleCat.restrictScalars σ.toRingHom).map i.hom)
      (1 : R ⧸ RingHom.ker f.toRingHom) = Ideal.Quotient.mk _ (algebraMap K R weight))
    {ι : Type v} [Fintype ι] (basis : Module.Basis ι K (PointConormalFiber f e)) (w : ι → K)
    (hWeight : ∀ j, pointConormalAutomorphism σ hp hi (basis j) = w j • basis j)
    {N : ℕ} (hN : r ≤ N) :
    let : Algebra R K := (e.comp f).toRingHom.toAlgebra
    pointTorSemilinearEulerTrace K R σ.toRingEquiv (AlgHom.congr_fun hp) g N = weight * ∏ j, (1 - w j) := by
  let : Algebra R K := (e.comp f).toRingHom.toAlgebra
  let : IsScalarTower K R K := IsScalarTower.of_algebraMap_eq fun c ↦ ((e.comp f).commutes c).symm
  let hσ : ∀ x, algebraMap R K (σ.toRingEquiv x) = algebraMap R K x := AlgHom.congr_fun hp
  let hIdeal := equationIdeal_le_of_kernel_preserved a σ hSpan hi
  let t := algebraMap K R weight
  have hOne' : (i.inv ≫ g ≫ (ModuleCat.restrictScalars σ.toRingHom).map i.hom)
      (1 : R ⧸ RingHom.ker f.toRingHom) = Ideal.Quotient.mk _ (σ t) := by
    rw [show σ t = t from σ.commutes weight]
    exact hOne
  obtain ⟨j, hTorus⟩ := exists_weightedEquiv_of_ideal_generator a σ.toRingEquiv hIdeal g
    hSpan.symm i t hOne'
  have hZero (k : Fin r) : algebraMap R K (a k) = 0 := by
    have hk : a k ∈ RingHom.ker f.toRingHom := hSpan ▸ Ideal.subset_span ⟨ULift.up k, rfl⟩
    have hfk : f (a k) = 0 := RingHom.mem_ker.mp hk
    change e (f (a k)) = 0
    rw [hfk, map_zero]
  have ht : algebraMap R K t = weight :=
    ((e.comp f).commutes weight).trans (Algebra.algebraMap_self_apply weight)
  have hTrace := eulerTrace_pointTorSemilinearAction_weightedEquiv K a ha hZero σ.toRingEquiv hσ
    hIdeal g j t hTorus
  have hEigen := groundFieldPointTorEulerTrace_eq_idealKernelConormalProd a ha σ hSpan hp hi basis w hWeight
  change groundFieldPointTorEulerTrace K σ.toRingEquiv hσ a hIdeal = _ at hEigen
  rw [ht, hEigen] at hTrace
  exact (pointTorSemilinearEulerTrace_eq_of_vanishingAbove K R σ.toRingEquiv hσ g hN
    (fun _ h ↦ isZero_pointTor_of_regularFrame_of_lt K R a ha hZero j h)).trans hTrace

section Local

set_option quotPrecheck false

variable [Algebra.FiniteType K R]
  (f : R →ₐ[K] B) (q : Ideal B) [q.IsPrime]
  (e : B →ₐ[K] K) (hq : q = RingHom.ker e.toRingHom)

local notation "Aₚ" => Localization.AtPrime (q.comap f.toRingHom)
local notation "fₚ" => Geometry.closedImmersionLocalAlgHom f q
local notation "eₚ" => rationalPointAtPrime q e hq
local notation "I" => RingHom.ker (fₚ).toRingHom

/-- At smooth points of a closed immersion, the weighted Euler product
computes the point Tor in every sufficiently long truncation. -/
theorem exists_pointTorSemilinearEuler_of_smoothClosedImmersion
    [Algebra.IsSmoothAt K (q.comap f.toRingHom)] [Algebra.IsSmoothAt K q]
    (hf : Function.Surjective f) (σ : (Aₚ) ≃ₐ[K] (Aₚ))
    (hp : ((eₚ).comp (fₚ)).comp σ.toAlgHom = (eₚ).comp (fₚ))
    (hi : ∀ x, (fₚ) (σ x) = 0 ↔ (fₚ) x = 0)
    {M : ModuleCat.{u} (Aₚ)} (g : M ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj M)
    (i : M ≅ ModuleCat.of (Aₚ) ((Aₚ) ⧸ I)) (weight : K)
    (hOne : (i.inv ≫ g ≫ (ModuleCat.restrictScalars σ.toRingHom).map i.hom)
      (1 : (Aₚ) ⧸ I) = Ideal.Quotient.mk _ (algebraMap K (Aₚ) weight))
    {ι : Type v} [Fintype ι] (basis : Module.Basis ι K (PointConormalFiber (fₚ) (eₚ))) (w : ι → K)
    (hWeight : ∀ j, pointConormalAutomorphism σ hp hi (basis j) = w j • basis j) :
    ∃ r, ∀ N, r ≤ N →
      let : Algebra (Aₚ) K := ((eₚ).comp (fₚ)).toRingHom.toAlgebra
      pointTorSemilinearEulerTrace K (Aₚ) σ.toRingEquiv (AlgHom.congr_fun hp) g N = weight * ∏ j, (1 - w j) := by
  obtain ⟨r, eqs, hGen, hReg⟩ := Geometry.exists_closedImmersionLocalRegularEquations f q hf
  let a : Fin r → (Aₚ) := fun j ↦ algebraMap R (Aₚ) (eqs j)
  have hKer : I = Ideal.map (algebraMap R (Aₚ)) (RingHom.ker f.toRingHom) :=
    Geometry.closedImmersionLocalAlgHom_ker f q hf
  have hSpan : Ideal.span (Set.range (finEquations a)) = I := by
    rw [hKer, ← hGen]
    apply congrArg Ideal.span
    ext x
    change x ∈ Set.range (finEquations a) ↔ x ∈ List.ofFn a
    rw [List.mem_ofFn']
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.down, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨ULift.up j, rfl⟩
  exact ⟨r, fun _ hN ↦ pointTorSemilinearEulerTrace_eq_weight_mul_kernelConormalProd
    (fₚ) (eₚ) σ hp hi a hReg.1 hSpan g i weight hOne basis w hWeight hN⟩

end Local

end QtSelection.Geometry.Character
