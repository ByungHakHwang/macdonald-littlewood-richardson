import QtSelection.Geometry.AffineFamily
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Extending a nested affine family over a valuation ring

The contracted ideal gives a quotient which is finite over the valuation ring
and contained in a vector space over its fraction field. This quotient is
torsion-free and hence finite free. Its generic fibre is the given one.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {σ R K : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {n m : ℕ}

/-- If the contracted quotient is finite over the valuation ring, the
contracted ideal is a family whose generic fibre is the given one. -/
theorem exists_valuationExtension_of_finite (F : AffineFamily σ K n)
    (hFinite : Module.Finite R
      (MvPolynomial σ R ⧸ F.ideal.comap (MvPolynomial.map (algebraMap R K)))) :
    ∃ F₀ : AffineFamily σ R n,
      F₀.ideal = F.ideal.comap (MvPolynomial.map (algebraMap R K)) ∧
      F₀.baseChange (algebraMap R K) = F := by
  let f := MvPolynomial.map (σ := σ) (algebraMap R K)
  let J := F.ideal.comap f
  have hgen : J.map f = F.ideal :=
    IsLocalization.map_under ((nonZeroDivisors R).map (MvPolynomial.C (σ := σ)))
      (MvPolynomial σ K) F.ideal
  let A := MvPolynomial σ R ⧸ J
  let W := MvPolynomial σ K ⧸ F.ideal
  let _ : Module.Finite R A := hFinite
  let ι : A →ₐ[R] W :=
    Ideal.quotientMapₐ F.ideal (MvPolynomial.mapAlgHom (Algebra.ofId R K)) le_rfl
  have hι : Function.Injective ι := Ideal.quotientMap_injective
  let _ : Module.IsTorsionFree R W := Module.IsTorsionFree.comap (algebraMap R K)
    (fun r hr => IsRegular.of_ne_zero (by
      intro hz
      exact hr.ne_zero ((IsFractionRing.to_map_eq_zero_iff (R := R) (K := K)).mp hz)))
    (fun r w => IsScalarTower.algebraMap_smul K r w)
  let _ : Module.IsTorsionFree R A := hι.moduleIsTorsionFree ι ι.toLinearMap.map_smul
  let _ : Module.Flat R A := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  let _ : Module.Free R A := Module.free_of_flat_of_isLocalRing
  have hrank (p : PrimeSpectrum R) : Module.rankAtStalk (R := R) A p = n := by
    let q : PrimeSpectrum K := ⟨⊥, inferInstance⟩
    have he := congrFun (Module.rankAtStalk_eq_of_equiv
      (quotientBaseChangeEquiv (S := K) J).toLinearEquiv) q
    rw [hgen] at he
    change Module.rankAtStalk (R := K) (K ⊗[R] A) q =
      Module.rankAtStalk (R := K) W q at he
    rw [Module.rankAtStalk_baseChange, F.rankAtStalk_eq, Module.rankAtStalk_eq_finrank_of_free]
      at he
    rw [Module.rankAtStalk_eq_finrank_of_free]
    exact he
  let F₀ : AffineFamily σ R n := ⟨J, inferInstance, inferInstance, hrank⟩
  exact ⟨F₀, rfl, AffineFamily.ext hgen⟩

/-- A nested generic family extends by contracting its ideal over the valuation ring. -/
theorem exists_valuationExtension (G : AffineFamily σ R m) (F : AffineFamily σ K n)
    (h : (G.baseChange (algebraMap R K)).ideal ≤ F.ideal) :
    ∃ F₀ : AffineFamily σ R n, G.ideal ≤ F₀.ideal ∧ F₀.baseChange (algebraMap R K) = F := by
  let J := F.ideal.comap (MvPolynomial.map (σ := σ) (algebraMap R K))
  have hJ : G.ideal ≤ J := Ideal.map_le_iff_le_comap.mp h
  let π : (MvPolynomial σ R ⧸ G.ideal) →ₐ[R] MvPolynomial σ R ⧸ J :=
    Ideal.quotientMapₐ J (AlgHom.id R _) hJ
  have hπ : Function.Surjective π := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨Ideal.Quotient.mk G.ideal p, rfl⟩
  obtain ⟨F₀, hF₀, hF⟩ :=
    exists_valuationExtension_of_finite F (Module.Finite.of_surjective π.toLinearMap hπ)
  exact ⟨F₀, hF₀ ▸ hJ, hF⟩

end QtSelection.Geometry.AffineFamily
