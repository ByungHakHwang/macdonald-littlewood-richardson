import QtSelection.Geometry.AffineFamily.ResidualDeterminantCoinductionFullCongr
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualKernelEqualFamilies

/-!
# Coinduction evaluation under equality of the classified families
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

open Canonical MonomialChart.Atlas

set_option quotPrecheck false
set_option maxRecDepth 2500

set_option hygiene false
local notation "H[" J "]" => Dual R (⋀[R]^n (MvPolynomial σ R ⧸ (J).ideal))
local notation "J[" I "]" => Dual R (⋀[R]^(n + 1) (MvPolynomial σ R ⧸ (I).ideal))
local notation "L" => containmentKernel F G h
set_option hygiene true

variable {σ R A B : Type*} [CommRing R]
  [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
  [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Projective R B]
  {n : ℕ} (F F' : AffineFamily σ R n) (G G' : AffineFamily σ R (n + 1))
  (h : G.ideal ≤ F.ideal) (h' : G'.ideal ≤ F'.ideal)
  (hF : F = F') (hG : G = G')

/-- The actual quotient equality induces transport of a determinant
functional by the exterior power of its canonical quotient equivalence. -/
def familyDeterminantDualCongr {m : ℕ} (Q Q' : AffineFamily σ R m) (hq : Q = Q') :
    Dual R (⋀[R]^m (MvPolynomial σ R ⧸ Q.ideal)) →ₗ[R]
      Dual R (⋀[R]^m (MvPolynomial σ R ⧸ Q'.ideal)) :=
  LinearMap.dualMap (exteriorPower.map m
    (Ideal.quotientEquivAlgOfEq R (congrArg AffineFamily.ideal hq.symm)).toLinearMap)

@[simp]
theorem familyDeterminantDualCongr_refl {m : ℕ} (Q : AffineFamily σ R m) :
    familyDeterminantDualCongr Q Q rfl = LinearMap.id := by
  have hr : (Ideal.quotientEquivAlgOfEq R (rfl : Q.ideal = Q.ideal)).toLinearMap =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.quotientEquivAlgOfEq_mk R rfl p
  unfold familyDeterminantDualCongr
  rw [hr, exteriorPower.map_id]
  rfl

/-- If two coordinate systems classify the same embedded families and
give the same smaller relative dual, their larger coinduced functionals
have the same value on corresponding residual vectors. -/
theorem containmentDeterminantCoinducedEquiv_familyCongr_eval
    (i : A ≃ₐ[R] B) (e : (A ⊗[R] H[F]) ≃ₗ[A] affineAlgebraDual R A)
    (e' : (B ⊗[R] H[F']) ≃ₗ[B] affineAlgebraDual R B)
    (he : ∀ (ℓ : H[F]) (a : A),
      (e' ((1 : B) ⊗ₜ[R] familyDeterminantDualCongr F F' hF ℓ)).eval (i a) =
        (e ((1 : A) ⊗ₜ[R] ℓ)).eval a)
    (a b : A) (d : J[G]) (y : L) :
    ((containmentDeterminantCoinducedEquiv F' G' h' B e'
        (i a ⊗ₜ[R] familyDeterminantDualCongr G G' hG d)).eval (i b))
        (containmentKernelCongr h h' hF hG y) =
      ((containmentDeterminantCoinducedEquiv F G h A e (a ⊗ₜ[R] d)).eval b) y := by
  subst F'
  subst G'
  simp only [familyDeterminantDualCongr_refl, LinearMap.id_apply] at he ⊢
  exact congrArg (fun ℓ : Dual R L ↦ ℓ y)
    (containmentDeterminantCoinducedEquiv_algebraCongr_eval_all F G h i e e' he a b d)

end QtSelection.Geometry.AffineFamily
