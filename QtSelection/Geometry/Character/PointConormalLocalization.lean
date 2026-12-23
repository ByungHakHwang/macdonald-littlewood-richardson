import QtSelection.Geometry.Character.LocalClosedImmersionQuotient
import QtSelection.Geometry.Character.PointConormalNaturality

/-!
# Point conormal fibers are unchanged by localization at the point
-/

noncomputable section

open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Character

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]
variable (f : A →ₐ[K] B) (q : Ideal B) [q.IsPrime]

local notation "p" => Ideal.comap f.toRingHom q
local notation "T" => Localization.AtPrime p
local notation "R" => Localization.AtPrime q

private theorem rationalPointAtPrime_isUnit (e : B →ₐ[K] K)
    (hq : q = RingHom.ker e.toRingHom) (s : Ideal.primeCompl q) :
    IsUnit (e.toRingHom s) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hmem : s.val ∈ RingHom.ker e.toRingHom := RingHom.mem_ker.mpr h
  have hs : s.val ∉ q := s.property
  exact hs (hq.symm ▸ hmem)

/-- The rational evaluation extended to the local algebra of its kernel. -/
def rationalPointAtPrime (e : B →ₐ[K] K) (hq : q = RingHom.ker e.toRingHom) :
    R →ₐ[K] K := by
  let v : R →+* K := IsLocalization.lift (rationalPointAtPrime_isUnit q e hq)
  refine ⟨v, fun k ↦ ?_⟩
  change v (algebraMap K R k) = algebraMap K K k
  rw [IsScalarTower.algebraMap_apply K B R]
  exact (IsLocalization.lift_eq (rationalPointAtPrime_isUnit q e hq)
    (algebraMap K B k)).trans (e.commutes k)

@[simp] theorem rationalPointAtPrime_algebraMap (e : B →ₐ[K] K)
    (hq : q = RingHom.ker e.toRingHom) (b : B) :
    rationalPointAtPrime q e hq (algebraMap B R b) = e b :=
  IsLocalization.lift_eq (rationalPointAtPrime_isUnit q e hq) b

variable (hf : Function.Surjective f) (e : B →ₐ[K] K)
  (hq : q = RingHom.ker e.toRingHom)

local notation "fₚ" => closedImmersionLocalAlgHom f q
local notation "eₚ" => rationalPointAtPrime q e hq

private theorem point_algebraMap_eq (x : A) :
    (eₚ) ((fₚ) (algebraMap A T x)) = e (f x) := by
  rw [closedImmersionLocalAlgHom_algebraMap, rationalPointAtPrime_algebraMap]

section BaseChange

variable {A T₀ K M N : Type u} [CommRing A] [CommRing T₀] [CommRing K]
  [Algebra A T₀] [Algebra A K] [Algebra T₀ K] [IsScalarTower A T₀ K]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module T₀ N]

private def pointFiberOfBaseChange (u : T₀ ⊗[A] M ≃ₗ[T₀] N) :
    K ⊗[A] M ≃ₗ[K] K ⊗[T₀] N :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange A T₀ K K M).symm.trans
    (u.baseChange (A := K))

private theorem pointFiberOfBaseChange_tmul (u : T₀ ⊗[A] M ≃ₗ[T₀] N) (c : K) (x : M) :
    pointFiberOfBaseChange u (c ⊗ₜ[A] x) = c ⊗ₜ[T₀] u ((1 : T₀) ⊗ₜ[A] x) := by
  rw [pointFiberOfBaseChange, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul]

end BaseChange

/-- The actual conormal fiber over the affine chart agrees with the actual
conormal fiber over the localized defining map. -/
def pointConormalLocalizationEquiv :
    PointConormalFiber f e ≃ₗ[K] PointConormalFiber (fₚ) (eₚ) := by
  letI : Algebra A K := (e.comp f).toRingHom.toAlgebra
  letI : Algebra T K := ((eₚ).comp (fₚ)).toRingHom.toAlgebra
  letI : IsScalarTower A T K := IsScalarTower.of_algebraMap_eq' <|
    RingHom.ext fun x ↦ (point_algebraMap_eq f q e hq x).symm
  have hCompl : Submonoid.map f.toRingHom (Ideal.primeCompl p) = Ideal.primeCompl q :=
    Submonoid.map_comap_eq_of_surjective hf (Ideal.primeCompl q)
  let j := RingHom.toKerIsLocalization T R f.toRingHom
    (hCompl.symm ▸ Submonoid.le_comap_map (Ideal.primeCompl p))
  letI : IsLocalizedModule (Ideal.primeCompl p) j :=
    RingHom.toKerIsLocalization_isLocalizedModule (S := T) R f.toRingHom hCompl
  exact pointFiberOfBaseChange (K := K) (IsLocalizedModule.isBaseChange (Ideal.primeCompl p) T j).equiv

private theorem localKernel_algebraMap (x : RingHom.ker f.toRingHom) :
    (fₚ) (algebraMap A T x) = 0 := by
  have hx : f (x : A) = 0 := RingHom.mem_ker.mp x.property
  rw [closedImmersionLocalAlgHom_algebraMap, hx, map_zero]

/-- The localization comparison sends each actual equation class to the
class of the same equation in the local defining ideal. -/
@[simp] theorem pointConormalLocalizationEquiv_tmul (c : K) (x : RingHom.ker f.toRingHom) :
    let : Algebra A K := (e.comp f).toRingHom.toAlgebra
    let : Algebra T K := ((eₚ).comp (fₚ)).toRingHom.toAlgebra
    pointConormalLocalizationEquiv f q hf e hq (c ⊗ₜ[A] x) =
      c ⊗ₜ[T] (⟨algebraMap A T x, localKernel_algebraMap f q x⟩ :
        RingHom.ker (fₚ).toRingHom) := by
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  let : Algebra T K := ((eₚ).comp (fₚ)).toRingHom.toAlgebra
  let : IsScalarTower A T K := IsScalarTower.of_algebraMap_eq' <|
    RingHom.ext fun x ↦ (point_algebraMap_eq f q e hq x).symm
  unfold pointConormalLocalizationEquiv
  dsimp only
  erw [pointFiberOfBaseChange_tmul, IsBaseChange.equiv_tmul, one_smul]
  rfl

end QtSelection.Geometry.Character
