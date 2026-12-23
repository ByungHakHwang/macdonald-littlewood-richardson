import QtSelection.Geometry.AffineFamily.ResidualPoint
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Base change of the difference line of an embedded incidence
-/

noncomputable section

open scoped TensorProduct
open MvPolynomial LinearMap

namespace QtSelection.Geometry.AffineFamily

set_option backward.isDefEq.respectTransparency false

variable {σ R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {n m : ℕ}

variable (T) (F : AffineFamily σ R n) (G : AffineFamily σ R m) (h : G.ideal ≤ F.ideal)

local notation "a" => algebraMap R T
local notation "F'" => F.baseChange a
local notation "G'" => G.baseChange a
local notation "h'" => baseChange_ideal_le F G h a
local notation "A" => MvPolynomial σ R ⧸ G.ideal
local notation "L" => containmentKernel F G h
local notation "π" => AlgHom.toLinearMap (containmentQuotient F G h)
local notation "π'" => AlgHom.toLinearMap (containmentQuotient F' G' h')

/-- The two canonical quotient base changes commute with the nested restriction map. -/
theorem containmentQuotient_baseChange_comp :
    (π').comp (quotientBaseChangeEquiv (S := T) G.ideal).toLinearMap =
      (quotientBaseChangeEquiv (S := T) F.ideal).toLinearMap.comp ((π).baseChange T) := by
  let f := (π').comp (quotientBaseChangeEquiv (S := T) G.ideal).toLinearMap
  let g := (quotientBaseChangeEquiv (S := T) F.ideal).toLinearMap.comp ((π).baseChange T)
  suffices e : f = g from e
  apply LinearMap.restrictScalars_injective R
  apply TensorProduct.ext'
  intro t x
  change f (t ⊗ₜ[R] x) = g (t ⊗ₜ[R] x)
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ht : t ⊗ₜ[R] Ideal.Quotient.mk G.ideal q =
      t • ((1 : T) ⊗ₜ[R] Ideal.Quotient.mk G.ideal q) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, map_smul, map_smul]
  congr 1

/-- The larger quotient identifies the scalar extension of the nested
kernel with the nested kernel after base change. -/
theorem containmentKernel_baseChange_eq_range :
    containmentKernel F' G' h' =
    LinearMap.range ((quotientBaseChangeEquiv (S := T) G.ideal).toLinearMap.comp ((L).subtype.baseChange T)) := by
  have hex : Function.Exact (L).subtype π := (π).exact_subtype_ker_map
  have hsur : Function.Surjective π := containmentQuotient_surjective F G h
  have hexT := lTensor_exact T hex hsur
  have hr : LinearMap.range ((L).subtype.baseChange T) = LinearMap.ker ((π).baseChange T) := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact (hexT x).symm
  let e := (quotientBaseChangeEquiv (S := T) G.ideal).toLinearEquiv
  let k := (quotientBaseChangeEquiv (S := T) F.ideal).toLinearEquiv
  have he : (π').comp e.toLinearMap = k.toLinearMap.comp ((π).baseChange T) :=
    containmentQuotient_baseChange_comp T F G h
  have hker : (LinearMap.ker π').comap e.toLinearMap = LinearMap.ker ((π).baseChange T) := by
    rw [← LinearMap.ker_comp, he, LinearEquiv.ker_comp]
  change LinearMap.ker π' = LinearMap.range (e.toLinearMap.comp ((L).subtype.baseChange T))
  rw [LinearMap.range_comp, hr, ← hker, Submodule.map_comap_eq_of_surjective e.surjective]

/-- In particular, a generator of the difference line remains its generator
after extending the coefficient ring. -/
theorem containmentKernel_baseChange_of_span (x : A)
    (hx : L = Submodule.span R {x}) :
    containmentKernel F' G' h' =
      Submodule.span T {quotientBaseChangeEquiv (S := T) G.ideal (1 ⊗ₜ[R] x)} := by
  rw [containmentKernel_baseChange_eq_range T F G h, LinearMap.range_comp]
  change ((L).baseChange T).map (quotientBaseChangeEquiv (S := T) G.ideal).toLinearMap = _
  rw [hx, Submodule.baseChange_span, Set.image_singleton, Submodule.map_span, Set.image_singleton]
  rfl

end QtSelection.Geometry.AffineFamily
