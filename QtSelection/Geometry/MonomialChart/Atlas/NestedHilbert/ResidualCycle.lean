import QtSelection.Geometry.AffineFamily.ResidualPoint
import QtSelection.Geometry.CycleForm.PlaneBlocks

/-!
# The cycle of a containing family and its residual factor

Over a field the exact sequence of the two nested quotients gives a basis
adapted to the residual line. Multiplication by either axis has an upper
block-triangular matrix, with the residual scalar on its first diagonal block.
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

open MvPolynomial QuadraticChart

universe u

variable {K : Type u} [Field K]

variable {n : ℕ} (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K (n + 1))
variable (h : G.ideal ≤ F.ideal)

local notation "A" => MvPolynomial PlaneVar K ⧸ G.ideal
local notation "B" => MvPolynomial PlaneVar K ⧸ F.ideal
local notation "L" => AffineFamily.containmentKernel F G h
local notation "π" => AffineFamily.containmentQuotient F G h
local notation "res" => AffineFamily.residualPoint G h

/-- The containing cycle is the smaller cycle times the distinguished
residual linear factor, without any disjointness hypothesis. -/
theorem planeFamilyForm_nested :
    planeFamilyForm G = (Polynomial.X - Polynomial.C (linearForm
      (AffineFamily.residualPoint G h (X .x), AffineFamily.residualPoint G h (X .y)))) * planeFamilyForm F := by
  classical
  have hr := AffineFamily.containmentKernel_rankAtStalk F G h
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  have hL : Module.finrank K L = 1 := by
    rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply] at hr
    exact hr
  let e : (A ⧸ L) ≃ₗ[K] B := (π).toLinearMap.quotKerEquivOfSurjective
    (AffineFamily.containmentQuotient_surjective F G h)
  let bL := Module.finBasisOfFinrankEq K L hL
  let bB := Module.finBasis K B
  let bQ := bB.map e.symm
  let b := bL.sumQuot bQ
  have he (a : A) : e ((L).mkQ a) = π a :=
    LinearMap.quotKerEquivOfSurjective_apply_mk _ _ a
  have hbR (i : Fin (Module.finrank K B)) (a : A) : b.repr a (Sum.inr i) = bB.repr (π a) i := by
    rw [show b = bL.sumQuot bQ from rfl, Module.Basis.sumQuot_repr_inr]
    change bB.repr (e ((L).mkQ a)) i = _
    rw [he]
  have hbV (i : Fin (Module.finrank K B)) : π (b (Sum.inr i)) = bB i := by
    rw [← he]
    change e (Submodule.Quotient.mk ((bL.sumQuot bQ) (Sum.inr i))) = bB i
    rw [Module.Basis.sumQuot_inr]
    change e (e.symm (bB i)) = _
    rw [LinearEquiv.apply_symm_apply]
  have hBlock (p : MvPolynomial PlaneVar K) : ∃ U : Matrix (Fin 1) (Fin (Module.finrank K B)) K,
      Algebra.leftMulMatrix b (Ideal.Quotient.mk G.ideal p) =
        Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin 1 ↦ res p)) U 0
          (Algebra.leftMulMatrix bB (Ideal.Quotient.mk F.ideal p)) := by
    let a := Ideal.Quotient.mk G.ideal p
    refine ⟨Matrix.of fun i j ↦ b.repr (a * b (Sum.inr j)) (Sum.inl i), ?_⟩
    apply Matrix.ext
    intro i j
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change b.repr (a * b j) i = _
    rcases i with i | i <;> rcases j with j | j
    · rw [Matrix.fromBlocks_apply₁₁, show b (Sum.inl j) = (bL j : A) from Module.Basis.sumQuot_inl bL bQ j,
        show a * (bL j : A) = res p • (bL j : A) from AffineFamily.residualPoint_action G h p (bL j),
        map_smul]
      have hij : j = i := Subsingleton.elim _ _
      subst j
      rw [Matrix.diagonal_apply_eq, ← Module.Basis.sumQuot_inl bL bQ i, show bL.sumQuot bQ = b from rfl,
        b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · rfl
    · change b.repr (a * b (Sum.inl j)) (Sum.inr i) = 0
      have hz : π (b (Sum.inl j)) = 0 := by
        rw [show b (Sum.inl j) = (bL j : A) from Module.Basis.sumQuot_inl bL bQ j]
        exact LinearMap.mem_ker.mp (bL j).2
      rw [hbR, map_mul, hz, mul_zero, map_zero]
      rfl
    · rw [Matrix.fromBlocks_apply₂₂, hbR, map_mul, hbV, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rfl
  obtain ⟨U, hU⟩ := hBlock (X .x)
  obtain ⟨V, hV⟩ := hBlock (X .y)
  change planeQuotientForm G.ideal = _ * planeQuotientForm F.ideal
  rw [planeQuotientForm_eq_of_basis G.ideal b, planeQuotientForm_eq_of_basis F.ideal bB,
    formOfAlgebra, formOfAlgebra, hU, hV, form_upperBlocks, form_diagonal]
  simp [linearForm]

end QtSelection.Geometry.CycleForm
