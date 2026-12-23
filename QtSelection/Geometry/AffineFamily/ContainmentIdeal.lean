import QtSelection.Geometry.AffineFamily
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The coefficient ideal of a containment of affine families
-/

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

set_option backward.isDefEq.respectTransparency false

variable {σ R S : Type*} [CommRing R] [CommRing S] {n m : ℕ}

/-- The equations for the family `F` to be contained in the family `G`.
They are the linear-dual coefficients of the equations of `G` in the
finite projective coordinate algebra of `F`. -/
def containmentIdeal (F : AffineFamily σ R n) (G : AffineFamily σ R m) : Ideal R :=
  Ideal.span {c | ∃ p ∈ G.ideal, ∃ φ : (MvPolynomial σ R ⧸ F.ideal) →ₗ[R] R,
    φ (Ideal.Quotient.mk F.ideal p) = c}

theorem containmentIdeal_coeff_mem (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    {p : MvPolynomial σ R} (hp : p ∈ G.ideal) (φ : (MvPolynomial σ R ⧸ F.ideal) →ₗ[R] R) :
    φ (Ideal.Quotient.mk F.ideal p) ∈ F.containmentIdeal G :=
  Ideal.subset_span ⟨p, hp, φ, rfl⟩

private theorem one_tmul_eq_zero_iff_dual [Algebra R S] {M : Type*}
    [AddCommMonoid M] [Module R M] [Module.Projective R M] (x : M) :
    (1 : S) ⊗ₜ[R] x = 0 ↔ ∀ φ : M →ₗ[R] R, algebraMap R S (φ x) = 0 := by
  constructor
  · intro hx φ
    have h := congrArg (fun z : S ⊗[R] M ↦ TensorProduct.AlgebraTensorModule.rid R S S
      (φ.baseChange S z)) hx
    simpa only [LinearMap.baseChange_tmul, map_zero, TensorProduct.AlgebraTensorModule.rid_tmul,
      Algebra.smul_def, mul_one] using h
  · intro h
    classical
    obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := M)
    have hx : x = ∑ y ∈ (s x).support, s x y • y := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum, id_eq] using (hs x).symm
    calc
      (1 : S) ⊗ₜ[R] x = (1 : S) ⊗ₜ[R] (∑ y ∈ (s x).support, s x y • y) :=
        congrArg (fun y : M ↦ (1 : S) ⊗ₜ[R] y) hx
      _ = 0 := by
        rw [TensorProduct.tmul_sum]
        apply Finset.sum_eq_zero
        intro y _
        have h₀ : algebraMap R S (s x y) = 0 := h ((Finsupp.lapply y).comp s)
        have h₁ : s x y • (1 : S) = 0 := by rw [Algebra.smul_def, mul_one, h₀]
        exact (TensorProduct.smul_tmul (s x y) (1 : S) y).symm.trans (by rw [h₁, TensorProduct.zero_tmul])

private theorem map_mem_baseChangeIdeal_iff (F : AffineFamily σ R n) (f : R →+* S)
    (p : MvPolynomial σ R) :
    MvPolynomial.map f p ∈ (F.baseChange f).ideal ↔
      ∀ φ : (MvPolynomial σ R ⧸ F.ideal) →ₗ[R] R, f (φ (Ideal.Quotient.mk F.ideal p)) = 0 := by
  let _ : Algebra R S := f.toAlgebra
  let e := quotientBaseChangeEquiv (S := S) F.ideal
  have he : e (1 ⊗ₜ[R] Ideal.Quotient.mk F.ideal p) =
      Ideal.Quotient.mk (F.baseChange f).ideal (MvPolynomial.map f p) := by
    rw [show e = quotientBaseChangeEquiv (S := S) F.ideal from rfl,
      quotientBaseChangeEquiv, AlgEquiv.trans_apply,
      Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul,
      Ideal.quotientEquivAlg_mk, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    rfl
  have hz : e (1 ⊗ₜ[R] Ideal.Quotient.mk F.ideal p) = 0 ↔
      (1 : S) ⊗ₜ[R] Ideal.Quotient.mk F.ideal p = 0 := by
    rw [← map_zero e, e.injective.eq_iff]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← he, hz]
  exact one_tmul_eq_zero_iff_dual _

/-- On any affine test base, the containment ideal vanishes exactly when the
base-changed family `F` is contained in the base-changed family `G`. -/
theorem containmentIdeal_le_ker_iff (F : AffineFamily σ R n) (G : AffineFamily σ R m) (f : R →+* S) :
    F.containmentIdeal G ≤ RingHom.ker f ↔ (G.baseChange f).ideal ≤ (F.baseChange f).ideal := by
  rw [baseChange_ideal f G, Ideal.map_le_iff_le_comap]
  constructor
  · intro h p hp
    exact (map_mem_baseChangeIdeal_iff F f p).mpr fun φ ↦
      RingHom.mem_ker.mp (h (containmentIdeal_coeff_mem F G hp φ))
  · intro h
    apply Ideal.span_le.mpr
    rintro _ ⟨p, hp, φ, rfl⟩
    exact RingHom.mem_ker.mpr ((map_mem_baseChangeIdeal_iff F f p).mp (h hp) φ)

/-- The containment ideal is the smallest ideal modulo which the
prescribed family containment holds. -/
theorem containmentIdeal_le_iff_containsModulo (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    (J : Ideal R) :
    F.containmentIdeal G ≤ J ↔
      (G.baseChange (Ideal.Quotient.mk J)).ideal ≤ (F.baseChange (Ideal.Quotient.mk J)).ideal := by
  simpa only [Ideal.mk_ker] using containmentIdeal_le_ker_iff F G (Ideal.Quotient.mk J)

/-- The coefficient ideal defining containment commutes with arbitrary base change. -/
theorem containmentIdeal_baseChange (F : AffineFamily σ R n) (G : AffineFamily σ R m) (f : R →+* S) :
    (F.baseChange f).containmentIdeal (G.baseChange f) = (F.containmentIdeal G).map f := by
  have h (J : Ideal S) : (F.baseChange f).containmentIdeal (G.baseChange f) ≤ J ↔
      (F.containmentIdeal G).map f ≤ J := by
    rw [containmentIdeal_le_iff_containsModulo, baseChange_comp, baseChange_comp,
      ← containmentIdeal_le_ker_iff, Ideal.map_le_iff_le_comap, ← RingHom.comap_ker, Ideal.mk_ker]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

end QtSelection.Geometry.AffineFamily
