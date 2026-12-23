import QtSelection.Geometry.Character.PointConormalNaturality

/-!
# The conormal of a diagonal at a rational point
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Algebra.TensorProduct TraceBridge

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] (e : A →ₐ[K] K)

local notation "m" => (Algebra.TensorProduct.lmul' K : A ⊗[K] A →ₐ[K] A)
local notation "p" => e.comp m
local notation "T" => PointDerivation e
local notation "N" => PointDerivation p ⧸ (restrictPointDerivation e m).range

private def diagonalPointDerivationCongr {r s : A →ₐ[K] K} (h : r = s) :
    PointDerivation r ≃ₗ[K] PointDerivation s :=
  h ▸ LinearEquiv.refl K (PointDerivation r)

@[simp]
private theorem diagonalPointDerivationCongr_apply {r s : A →ₐ[K] K} (h : r = s)
    (d : PointDerivation r) (x : A) : diagonalPointDerivationCongr h d x = d x := by
  subst s
  rfl

private def diagonalPointDerivationPair : PointDerivation p ≃ₗ[K] T × T :=
  (tensorPointDerivationEquiv p).trans
    (LinearEquiv.prodCongr
      (diagonalPointDerivationCongr (by rw [AlgHom.comp_assoc, lmul'_comp_includeLeft, AlgHom.comp_id]))
      (diagonalPointDerivationCongr (by rw [AlgHom.comp_assoc, lmul'_comp_includeRight, AlgHom.comp_id])))

@[simp]
private theorem diagonalPointDerivationPair_fst (d : PointDerivation p) (x : A) :
    (diagonalPointDerivationPair e d).1 x = d (x ⊗ₜ[K] (1 : A)) := by
  simp [diagonalPointDerivationPair, includeLeft_apply]

@[simp]
private theorem diagonalPointDerivationPair_snd (d : PointDerivation p) (x : A) :
    (diagonalPointDerivationPair e d).2 x = d ((1 : A) ⊗ₜ[K] x) := by
  simp [diagonalPointDerivationPair, includeRight_apply]

private def diagonalPointDerivationDifference : PointDerivation p →ₗ[K] T :=
  (LinearMap.snd K T T - LinearMap.fst K T T).comp (diagonalPointDerivationPair e).toLinearMap

@[simp]
private theorem diagonalPointDerivationDifference_apply (d : PointDerivation p) (x : A) :
    diagonalPointDerivationDifference e d x = d ((1 : A) ⊗ₜ[K] x) - d (x ⊗ₜ[K] (1 : A)) := by
  change (diagonalPointDerivationPair e d).2 x - (diagonalPointDerivationPair e d).1 x = _
  simp

private theorem diagonalPointDerivationPair_restrict (d : T) :
    diagonalPointDerivationPair e (restrictPointDerivation e m d) = (d, d) := by
  let : Algebra A K := e.toRingHom.toAlgebra
  apply Prod.ext <;> apply Derivation.ext <;> intro x <;> simp [lmul'_apply_tmul]

private theorem diagonalPointDerivationDifference_ker :
    (diagonalPointDerivationDifference e).ker = (restrictPointDerivation e m).range := by
  ext d
  constructor
  · intro hd
    have he : (diagonalPointDerivationPair e d).2 = (diagonalPointDerivationPair e d).1 :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp hd)
    refine ⟨(diagonalPointDerivationPair e d).1, (diagonalPointDerivationPair e).injective ?_⟩
    rw [diagonalPointDerivationPair_restrict]
    exact Prod.ext rfl he.symm
  · rintro ⟨d', rfl⟩
    apply LinearMap.mem_ker.mpr
    change (diagonalPointDerivationPair e (restrictPointDerivation e m d')).2 -
      (diagonalPointDerivationPair e (restrictPointDerivation e m d')).1 = 0
    rw [diagonalPointDerivationPair_restrict, sub_self]

private theorem diagonalPointDerivationDifference_surjective :
    Function.Surjective (diagonalPointDerivationDifference e) := by
  intro d
  refine ⟨(diagonalPointDerivationPair e).symm (0, d), ?_⟩
  change (diagonalPointDerivationPair e ((diagonalPointDerivationPair e).symm (0, d))).2 -
    (diagonalPointDerivationPair e ((diagonalPointDerivationPair e).symm (0, d))).1 = d
  rw [LinearEquiv.apply_symm_apply, sub_zero]

/-- The normal tangent quotient of the diagonal is the tangent space of one
factor, by taking the second component minus the first. -/
def diagonalPointNormalEquiv : N ≃ₗ[K] T :=
  (Submodule.quotEquivOfEq _ _ (diagonalPointDerivationDifference_ker e).symm).trans
    ((diagonalPointDerivationDifference e).quotKerEquivOfSurjective
      (diagonalPointDerivationDifference_surjective e))

@[simp]
theorem diagonalPointNormalEquiv_mk_apply (d : PointDerivation p) (x : A) :
    diagonalPointNormalEquiv e ((restrictPointDerivation e m).range.mkQ d) x =
      d ((1 : A) ⊗ₜ[K] x) - d (x ⊗ₜ[K] (1 : A)) :=
  diagonalPointDerivationDifference_apply e d x

private theorem diagonalMultiplication_surjective : Function.Surjective m := by
  intro x
  exact ⟨x ⊗ₜ[K] (1 : A), (lmul'_apply_tmul x 1).trans (mul_one x)⟩

section SimultaneousAction

variable (σ : A ≃ₐ[K] A)

local notation "τ" => Algebra.TensorProduct.congr σ σ

/-- Simultaneous application of an automorphism on the two factors restricts
along the diagonal to that automorphism. -/
theorem diagonalPointTensorEquiv_comp_mul : (m).comp (τ).toAlgHom = σ.toAlgHom.comp m := by
  apply Algebra.TensorProduct.ext'
  intro x y
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, lmul'_apply_tmul, map_mul]

/-- The simultaneous action fixes the diagonal point when it fixes the factor point. -/
theorem diagonalPointTensorEquiv_fixesPoint (hσ : e.comp σ.toAlgHom = e) :
    (p).comp (τ).toAlgHom = p := by
  rw [AlgHom.comp_assoc, diagonalPointTensorEquiv_comp_mul, ← AlgHom.comp_assoc, hσ]

/-- The simultaneous action preserves the defining ideal of the diagonal. -/
theorem diagonalPointTensorEquiv_preservesKernel (x : A ⊗[K] A) : m ((τ) x) = 0 ↔ m x = 0 := by
  have hx : m ((τ) x) = σ (m x) := DFunLike.congr_fun (diagonalPointTensorEquiv_comp_mul σ) x
  rw [hx]
  constructor
  · intro h
    exact σ.injective (h.trans (map_zero σ).symm)
  · intro h
    rw [h, map_zero]

local notation "hP" => diagonalPointTensorEquiv_fixesPoint e σ
local notation "hI" => diagonalPointTensorEquiv_preservesKernel σ

private theorem diagonalPointNormalEquiv_intertwines (hσ : e.comp σ.toAlgHom = e) (q : N) :
    diagonalPointNormalEquiv e
      (pullbackNormalTangent (τ).toAlgHom (hP hσ)
        (fun x ↦ (hI x).mpr x.property) diagonalMultiplication_surjective diagonalMultiplication_surjective q) =
      pullbackPointDerivation σ.toAlgHom hσ (diagonalPointNormalEquiv e q) := by
  obtain ⟨d, rfl⟩ := (restrictPointDerivation e m).range.mkQ_surjective q
  let : Algebra A K := e.toRingHom.toAlgebra
  apply Derivation.ext
  intro x
  simp only [pullbackNormalTangent_mk, diagonalPointNormalEquiv_mk_apply, pullbackPointDerivation_apply,
    AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]

end SimultaneousAction

section Conormal

variable [Algebra.FormallySmooth K A] [Algebra.FormallySmooth K (A ⊗[K] A)]
  [FiniteDimensional K (PointConormalFiber (Algebra.TensorProduct.lmul' K : A ⊗[K] A →ₐ[K] A) e)]

/-- The conormal fibre of the diagonal is the cotangent space of a single factor. -/
def diagonalPointConormalEquiv : PointConormalFiber m e ≃ₗ[K] Module.Dual K T := by
  let c : PointConormalFiber m e ≃ₗ[K] Module.Dual K N :=
    conormalFiberEquivNormalTangentDual m diagonalMultiplication_surjective e
  exact c.trans (diagonalPointNormalEquiv e).symm.dualMap

/-- The identification of diagonal conormal with the cotangent of one factor
preserves simultaneous automorphisms, acting dually on point derivations. -/
theorem diagonalPointConormalEquiv_intertwines (σ : A ≃ₐ[K] A) (hσ : e.comp σ.toAlgHom = e) :
    (diagonalPointConormalEquiv e).toLinearMap ∘ₗ
      (pointConormalAutomorphism (Algebra.TensorProduct.congr σ σ)
        (diagonalPointTensorEquiv_fixesPoint e σ hσ) (diagonalPointTensorEquiv_preservesKernel σ)).toLinearMap =
      (pullbackPointDerivation σ.toAlgHom hσ).dualMap ∘ₗ (diagonalPointConormalEquiv e).toLinearMap := by
  let τ := Algebra.TensorProduct.congr σ σ
  let hp := diagonalPointTensorEquiv_fixesPoint e σ hσ
  let hi := diagonalPointTensorEquiv_preservesKernel σ
  let hk (x : RingHom.ker (m).toRingHom) : m (τ x) = 0 := (hi x).mpr x.property
  let c := conormalFiberEquivNormalTangentDual m diagonalMultiplication_surjective e
  let E := diagonalPointNormalEquiv e
  let G := pullbackNormalTangent τ.toAlgHom hp hk
    diagonalMultiplication_surjective diagonalMultiplication_surjective
  have hNat := conormalFiberEquivNormalTangentDual_natural τ.toAlgHom hp hk
    diagonalMultiplication_surjective diagonalMultiplication_surjective
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨q, rfl⟩ := E.surjective y
  change c (pointConormalAutomorphism τ hp hi x) (E.symm (E q)) =
    c x (E.symm (pullbackPointDerivation σ.toAlgHom hσ (E q)))
  have hNorm : E (G q) = pullbackPointDerivation σ.toAlgHom hσ (E q) :=
    diagonalPointNormalEquiv_intertwines e σ hσ q
  rw [E.symm_apply_apply, ← hNorm, E.symm_apply_apply]
  exact DFunLike.congr_fun (DFunLike.congr_fun hNat x) q

end Conormal

end QtSelection.Geometry.Character
