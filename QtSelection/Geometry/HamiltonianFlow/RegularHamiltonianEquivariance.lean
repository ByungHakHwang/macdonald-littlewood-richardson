import QtSelection.Geometry.HamiltonianFlow.AffineRationalDensity
import QtSelection.Geometry.HamiltonianFlow.AutomorphismFixedIdeal
import QtSelection.Geometry.HamiltonianFlow.ChartWedgeTorus

/-!
# Equivariance of a regular Hamiltonian derivation
-/

open Set

namespace QtSelection.Geometry.HamiltonianFlow

open TraceBridge

universe u

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

private theorem pointDerivation_cast_apply {e₁ e₂ : A →ₐ[K] K} (h : e₁ = e₂)
    (D : PointDerivation e₁) (a : A) : (h ▸ D : PointDerivation e₂) a = D a := by
  subst e₂
  rfl

/-- A chart automorphism induces a surjection on the corresponding point
derivations, with inverse given by restriction along its inverse. -/
theorem restrictPointDerivation_surjective_of_algEquiv (e : A →ₐ[K] K) (φ : A ≃ₐ[K] A) :
    Function.Surjective (restrictPointDerivation e φ.toAlgHom) := by
  intro D
  have hComp : (e.comp φ.toAlgHom).comp φ.symm.toAlgHom = e := by
    ext a
    change e (φ (φ.symm a)) = e a
    rw [φ.apply_symm_apply]
  let D' : PointDerivation ((e.comp φ.toAlgHom).comp φ.symm.toAlgHom) :=
    restrictPointDerivation (e.comp φ.toAlgHom) φ.symm.toAlgHom D
  let : Algebra A K := (e.comp φ.toAlgHom).toRingHom.toAlgebra
  refine ⟨hComp ▸ D', Derivation.ext fun a ↦ ?_⟩
  rw [restrictPointDerivation_apply, pointDerivation_cast_apply]
  change D (φ.symm (φ a)) = D a
  rw [φ.symm_apply_apply]

variable {ι : Type*} [Fintype ι]

/-- If an automorphism scales the equation and the two-form by the same
scalar, its tangent map intertwines the exact Hamiltonian at every
point where the transported form is nondegenerate. -/
theorem restrict_regularHamiltonianAt_eq_of_same_weight
    (c a b : ι → A) (D : Derivation K A A) (f : A)
    (hD : regularContraction (K := K) c a b D.liftKaehlerDifferential =
      KaehlerDifferential.D K A f)
    (φ : A ≃ₐ[K] A) (χ : K) (hf : φ f = χ • f) (e : A →ₐ[K] K)
    (hForm : ∀ V W : PointDerivation e,
      pointedExactWedgeForm (e.comp φ.toAlgHom) c a b
        (restrictPointDerivation e φ.toAlgHom V) (restrictPointDerivation e φ.toAlgHom W) =
          χ * pointedExactWedgeForm e c a b V W)
    (hNondeg : ∀ F : PointDerivation (e.comp φ.toAlgHom),
      (∀ V : PointDerivation (e.comp φ.toAlgHom),
        pointedExactWedgeForm (e.comp φ.toAlgHom) c a b V F = 0) → F = 0) :
    restrictPointDerivation e φ.toAlgHom (regularDerivationAt e D) =
      regularDerivationAt (e.comp φ.toAlgHom) D := by
  let e' := e.comp φ.toAlgHom
  let T := restrictPointDerivation e φ.toAlgHom
  have hHamilton (z : A →ₐ[K] K) (F : PointDerivation z) :
      pointedExactWedgeForm z c a b (regularDerivationAt z D) F = F f := by
    simpa only [map_one, one_mul] using
      pointedExactWedgeForm_regularDerivationAt_eq z c a b D 1 f
        (by simpa only [one_smul] using hD) F
  have hTransport (F : PointDerivation e') :
      pointedExactWedgeForm e' c a b (T (regularDerivationAt e D)) F = F f := by
    obtain ⟨W, rfl⟩ := restrictPointDerivation_surjective_of_algEquiv e φ F
    rw [hForm, hHamilton, restrictPointDerivation_apply]
    change χ * W f = W (φ f)
    let : Algebra A K := e.toRingHom.toAlgebra
    rw [hf]
    exact (W.map_smul χ f).symm
  apply sub_eq_zero.mp
  apply hNondeg
  intro W
  rw [pointedExactWedgeForm_swap, ← pointedExactWedgeBilinForm_apply,
    map_sub, LinearMap.sub_apply, pointedExactWedgeBilinForm_apply,
    pointedExactWedgeBilinForm_apply, hTransport, hHamilton, sub_self, neg_zero]

omit [Fintype ι] in
private theorem eq_of_eval_eq_at_all_rationalPoints [IsAlgClosed K] [Algebra.FiniteType K A]
    [IsReduced A] {x y : A} (h : ∀ e : A →ₐ[K] K, e x = e y) : x = y := by
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have hDense : PrimeSpectrum.zeroLocus ((⊥ : Ideal A) : Set A) ⊆
      closure (closedPoints (PrimeSpectrum A)) := by
    rw [closure_closedPoints]
    exact subset_univ _
  apply sub_eq_zero.mp
  have hz : x - y ∈ (⊥ : Ideal A) := by
    apply mem_radicalIdeal_of_vanishing_dense ⊥ Ideal.isRadical_bot hDense
    intro p hp
    obtain ⟨e, he⟩ := exists_algHom_of_closedPoint (K := K) p hp
    rw [← he]
    change e (x - y) = 0
    rw [map_sub, h e, sub_self]
  exact hz

/-- On a reduced finite-type affine chart, the exact regular Hamiltonian
of an equation commutes with an automorphism when the equation and the
nondegenerate two-form scale with the same weight. -/
theorem regularHamiltonian_commute_of_same_weight [IsAlgClosed K] [Algebra.FiniteType K A]
    [IsReduced A] (c a b : ι → A) (D : Derivation K A A) (f : A)
    (hD : regularContraction (K := K) c a b D.liftKaehlerDifferential =
      KaehlerDifferential.D K A f)
    (φ : A ≃ₐ[K] A) (χ : K) (hf : φ f = χ • f)
    (hForm : ∀ (e : A →ₐ[K] K) (V W : PointDerivation e),
      pointedExactWedgeForm (e.comp φ.toAlgHom) c a b
        (restrictPointDerivation e φ.toAlgHom V) (restrictPointDerivation e φ.toAlgHom W) =
          χ * pointedExactWedgeForm e c a b V W)
    (hNondeg : ∀ (e : A →ₐ[K] K) (F : PointDerivation e),
      (∀ V : PointDerivation e, pointedExactWedgeForm e c a b V F = 0) → F = 0) :
    Function.Commute D φ := by
  intro x
  apply eq_of_eval_eq_at_all_rationalPoints (K := K)
  intro e
  have hEq := restrict_regularHamiltonianAt_eq_of_same_weight c a b D f hD φ χ hf e
    (hForm e) (hNondeg (e.comp φ.toAlgHom))
  simpa only [restrictPointDerivation_apply, regularDerivationAt_apply, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply] using DFunLike.congr_fun hEq x

end QtSelection.Geometry.HamiltonianFlow
