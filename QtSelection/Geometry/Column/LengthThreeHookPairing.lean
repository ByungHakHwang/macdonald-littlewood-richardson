import QtSelection.Geometry.Column.SplittingPairingTower
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The multiplication pairing on the six generators of the length-three hook

Reversing the order of the second set of generators makes the pairing matrix
upper triangular. Unit diagonal coefficients imply that the generators are
independent and that the multiplication pairing is perfect.
-/

noncomputable section

namespace QtSelection.Geometry.Column

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A spanning family whose multiplication pairing vanishes before the
anti-diagonal and has units on the anti-diagonal is a basis and gives a
perfect multiplication pairing. -/
theorem basis_and_perfect_pairing_of_unit_antidiagonal {n : ℕ} (g : Fin n → A)
    (τ : A →ₗ[R] R) (hSpan : Submodule.span R (Set.range g) = ⊤)
    (hBelow : ∀ i j : Fin n, i.val + j.val < n - 1 → τ (g i * g j) = 0)
    (hUnit : ∀ i : Fin n, IsUnit (τ (g i * g i.rev))) :
    ∃ b : Module.Basis (Fin n) R A, (⇑b = g) ∧
      Function.Bijective (splittingProductPairing τ) := by
  let M : Matrix (Fin n) (Fin n) R := fun i j ↦ τ (g j * g i.rev)
  have hTri : M.IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    apply hBelow
    rw [Fin.val_rev]
    omega
  have hDet : IsUnit M.det := by
    rw [Matrix.det_of_isUpperTriangular hTri]
    exact IsUnit.prod_univ_iff.mpr hUnit
  have hM : Function.Bijective M.mulVec := by
    have h := (Matrix.isUnit_iff_isUnit_det M).mpr hDet
    exact ⟨Matrix.mulVec_injective_of_isUnit h, Matrix.mulVec_surjective_iff_isUnit.mpr h⟩
  let c := Fintype.linearCombination R g
  have hC : Function.Surjective c :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination R g).mp hSpan
  have hEval (v : Fin n → R) (i : Fin n) : M.mulVec v i = τ (c v * g i.rev) := by
    change (∑ j, τ (g j * g i.rev) * v j) = τ ((∑ j, v j • g j) * g i.rev)
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
  have hIndependent : LinearIndependent R g := by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
    intro v w h
    apply hM.injective
    funext i
    rw [hEval, hEval, h]
  refine ⟨Module.Basis.mk hIndependent hSpan.ge, Module.Basis.coe_mk _ _, ?_⟩
  constructor
  · intro x y hxy
    obtain ⟨v, rfl⟩ := hC x
    obtain ⟨w, rfl⟩ := hC y
    apply congrArg c
    apply hM.injective
    funext i
    rw [hEval, hEval]
    exact LinearMap.congr_fun hxy (g i.rev)
  · intro φ
    obtain ⟨v, hv⟩ := hM.surjective (fun i ↦ φ (g i.rev))
    refine ⟨c v, LinearMap.ext_on_range hSpan (fun j ↦ ?_)⟩
    have h := congrFun hv j.rev
    rw [hEval, Fin.rev_rev] at h
    exact h

/-- The anti-diagonal criterion for the six ordered generators of the
length-three hook algebra. -/
theorem lengthThreeHook_basis_and_perfect_pairing (g : Fin 6 → A) (τ : A →ₗ[R] R)
    (hSpan : Submodule.span R (Set.range g) = ⊤)
    (hBelow : ∀ i j : Fin 6, i.val + j.val < 5 → τ (g i * g j) = 0)
    (hUnit : ∀ i : Fin 6, IsUnit (τ (g i * g i.rev))) :
    ∃ b : Module.Basis (Fin 6) R A, (⇑b = g) ∧
      Function.Bijective (splittingProductPairing τ) :=
  basis_and_perfect_pairing_of_unit_antidiagonal g τ hSpan hBelow hUnit

end QtSelection.Geometry.Column
