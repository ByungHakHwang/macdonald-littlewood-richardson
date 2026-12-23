import QtSelection.Geometry.Punctual.SignMatchingSection
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal

/-!
# Coefficient ideals commute with base change and affine localization
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.SignIdeal

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (S : Type*) [CommRing S] [Algebra R S]

/-- Scalar extension of the framed sign functional. -/
def baseChangeProjection (p : A →ₗ[R] R) : S ⊗[R] A →ₗ[S] S :=
  (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp (p.baseChange S)

@[simp]
theorem baseChangeProjection_tmul (p : A →ₗ[R] R) (s : S) (a : A) :
    baseChangeProjection S p (s ⊗ₜ[R] a) = (algebraMap R S (p a)) • s := by
  simp only [baseChangeProjection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul]
  exact (Algebra.smul_def (p a) s).trans (smul_eq_mul _ _).symm

private theorem baseChangeProjection_unique (p : A →ₗ[R] R) (p' : S ⊗[R] A →ₗ[S] S)
    (h : ∀ a, p' ((1 : S) ⊗ₜ[R] a) = algebraMap R S (p a)) :
    p' = baseChangeProjection S p := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    have hs : s • ((1 : S) ⊗ₜ[R] a) = s ⊗ₜ[R] a := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← hs, map_smul, map_smul, h, baseChangeProjection_tmul]
    simp only [smul_eq_mul, mul_one]

/-- Scalar extension of the algebra and the linear functional extends the projected ideal. -/
theorem projectedIdeal_baseChange (p : A →ₗ[R] R) (I : Ideal A) :
    projectedIdeal (baseChangeProjection S p)
        (I.map (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom) =
      (projectedIdeal p I).map (algebraMap R S) := by
  let f := baseChangeProjection S p
  let β : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  let J := (projectedIdeal p I).map (algebraMap R S)
  let U : Ideal (S ⊗[R] A) :=
    { carrier := {x | ∀ y, f (y * x) ∈ J}
      zero_mem' := by simp
      add_mem' := by
        intro x z hx hz y
        rw [mul_add, map_add]
        exact J.add_mem (hx y) (hz y)
      smul_mem' := by
        intro s x hx y
        change f (y * (s * x)) ∈ J
        rw [← mul_assoc]
        exact hx (y * s) }
  have hU : I.map β.toRingHom ≤ U := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change ∀ y, f (y * ((1 : S) ⊗ₜ[R] a)) ∈ J
    intro y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [add_mul, map_add]
      exact J.add_mem hx hy
    | tmul s x =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      dsimp only [f]
      rw [baseChangeProjection_tmul, smul_eq_mul]
      exact J.mul_mem_right _ (Ideal.mem_map_of_mem (algebraMap R S)
        (mem_projectedIdeal p (I.mul_mem_left x ha)))
  change projectedIdeal f (I.map β.toRingHom) = J
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    have h : ∀ y, f (y * a) ∈ J := hU ha
    change f a ∈ J
    simpa only [one_mul] using h 1
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    have ha' := mem_projectedIdeal f (Ideal.mem_map_of_mem β.toRingHom ha)
    change f ((1 : S) ⊗ₜ[R] a) ∈ _ at ha'
    change algebraMap R S (p a) ∈ projectedIdeal f (I.map β.toRingHom)
    simpa only [f, baseChangeProjection_tmul, smul_eq_mul, mul_one] using ha'

variable {S}

/-- A coefficient ideal is unchanged under an algebra equivalence carrying its functional. -/
theorem projectedIdeal_transport {B C : Type*} [CommRing B] [CommRing C]
    [Algebra S B] [Algebra S C] (e : B ≃ₐ[S] C) (p : B →ₗ[S] S) (I : Ideal B) :
    projectedIdeal (p.comp e.symm.toLinearMap) (I.map e.toRingHom) = projectedIdeal p I := by
  unfold projectedIdeal
  congr 1
  ext r
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨b, hb, rfl⟩ := Ideal.mem_image_of_mem_map_of_surjective e.toRingHom e.surjective hc
    exact ⟨b, hb, by simp⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨e b, Ideal.mem_map_of_mem e.toRingHom hb, by simp⟩

/-- On the actual localization of the algebra, the projected ideal is the
localization of the coefficient ideal for every compatible localized functional. -/
theorem projectedIdeal_localization (M : Submonoid R) (p : A →ₗ[R] R) (I : Ideal A)
    (p' : Localization (Algebra.algebraMapSubmonoid A M) →ₗ[Localization M] Localization M)
    (hp' : ∀ a, p' (algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a) =
      algebraMap R (Localization M) (p a)) :
    projectedIdeal p' (I.map (algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)))) =
      (projectedIdeal p I).map (algebraMap R (Localization M)) := by
  let e := Localization.tensorRightAlgEquiv M A
  let β : A →ₐ[R] Localization M ⊗[R] A := Algebra.TensorProduct.includeRight
  have he : e.toRingHom.comp β.toRingHom = algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) := by
    apply RingHom.ext
    intro a
    exact Localization.tensorRightAlgEquiv_apply_one_tmul M a
  have hProjection : p'.comp e.toLinearMap = baseChangeProjection (Localization M) p := by
    apply baseChangeProjection_unique
    intro a
    exact (congrArg p' (Localization.tensorRightAlgEquiv_apply_one_tmul M a)).trans (hp' a)
  have h' : p' = (baseChangeProjection (Localization M) p).comp e.symm.toLinearMap := by
    apply LinearMap.ext
    intro a
    have h := DFunLike.congr_fun hProjection (e.symm a)
    simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply] using h
  rw [h', ← he, ← Ideal.map_map, projectedIdeal_transport]
  exact projectedIdeal_baseChange (Localization M) p I

end QtSelection.Geometry.SignIdeal
