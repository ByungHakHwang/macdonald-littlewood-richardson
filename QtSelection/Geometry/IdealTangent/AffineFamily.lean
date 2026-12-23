import QtSelection.Algebra.DualPolynomial
import QtSelection.Geometry.AffineFamily
import QtSelection.Geometry.IdealTangent.FiniteFree

/-!
# First-order affine families and ideal tangents

For a finite flat affine family over a field, first-order families on the dual
numbers with that special fibre identify with the ideal-to-quotient Hom space.
The lifted basis preserves the specified length.
-/

noncomputable section

open MvPolynomial TrivSqZeroExt
open scoped QtSelection.Geometry

namespace QtSelection.DualPolynomial

open Geometry (dualScalarMap)

variable {σ R : Type*} [CommRing R]

/-- The polynomial dual-number decomposition also preserves dual scalars. -/
def polynomialDualAlgEquiv : MvPolynomial σ (DualNumber R) ≃ₐ[DualNumber R]
    DualNumber (MvPolynomial σ R) where
  __ := polynomialDualEquiv
  commutes' c := by
    change splitDualCoefficients (C c : MvPolynomial σ (DualNumber R)) = dualScalarMap c
    rw [splitDualCoefficients_C]
    apply TrivSqZeroExt.ext <;>
      simp [dualScalarMap, DualNumber.lift_apply_apply, TrivSqZeroExt.algebraMap_eq_inl']

/-- Reduction of the coefficient ring is the first component of polynomial
dual-number splitting. -/
theorem fst_comp_polynomialDualAlgEquiv :
    (fstHom (MvPolynomial σ R) (MvPolynomial σ R) (MvPolynomial σ R)).toRingHom.comp
        (polynomialDualAlgEquiv (σ := σ) (R := R)).toRingHom =
      MvPolynomial.map (fstHom R R R).toRingHom :=
  RingHom.ext splitDualCoefficients_fst

end QtSelection.DualPolynomial

namespace QtSelection.Geometry.AffineFamily

open DualPolynomial

variable {σ K : Type*} [Field K] {n : ℕ}

local notation "A" => MvPolynomial σ K
local notation "split" => polynomialDualAlgEquiv (σ := σ) (R := K)
local notation "red" => AlgHom.toRingHom (fstHom K K K)

/-- A first-order deformation with fixed special fibre. -/
abbrev TangentFibre (F : AffineFamily σ K n) :=
  {G : AffineFamily σ (DualNumber K) n // G.baseChange red = F}

private abbrev FiniteFlatLift (I : Ideal A) :=
  {L : Ideal (DualNumber A) // L.map (fstHom A A A).toRingHom = I ∧
    Module.Finite (DualNumber K) (DualNumber A ⧸ L) ∧
    Module.Flat (DualNumber K) (DualNumber A ⧸ L)}

/-- The quotient of a field-valued affine family has dimension its length. -/
theorem finrank_quotient (F : AffineFamily σ K n) :
    Module.finrank K (A ⧸ F.ideal) = n := by
  let p : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  have h := F.rankAtStalk_eq p
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply] at h
  exact h

private def tangentFibreToLift (F : AffineFamily σ K n) (G : F.TangentFibre) :
    FiniteFlatLift F.ideal := by
  let L := G.val.ideal.map (split).toRingHom
  let e := Ideal.quotientEquivAlg G.val.ideal L split rfl
  have hRed : L.map (fstHom A A A).toRingHom = F.ideal := by
    rw [show L.map (fstHom A A A).toRingHom =
      G.val.ideal.map (MvPolynomial.map red) from by
        change (G.val.ideal.map (split).toRingHom).map _ = _
        rw [Ideal.map_map, fst_comp_polynomialDualAlgEquiv]]
    exact congrArg AffineFamily.ideal G.property
  have hProjective : Module.Projective (DualNumber K) (DualNumber A ⧸ L) :=
    Module.Projective.of_equiv' e.toLinearEquiv
  exact ⟨L, hRed, Module.Finite.equiv e.toLinearEquiv, inferInstance⟩

private def tangentLiftBasis (F : AffineFamily σ K n) (L : FiniteFlatLift F.ideal) :
    Module.Basis (Fin n) (DualNumber K) (DualNumber A ⧸ L.val) := by
  let b := Module.finBasisOfFinrankEq K (A ⧸ F.ideal) F.finrank_quotient
  let v (i : Fin n) := (Ideal.Quotient.mk_surjective (I := F.ideal) (b i)).choose
  have hv (i : Fin n) : Ideal.Quotient.mk F.ideal (v i) = b i :=
    (Ideal.Quotient.mk_surjective (I := F.ideal) (b i)).choose_spec
  have hT := (isTangentLift_iff_finite_flat (k := K) L.val L.property.1).mpr L.property.2
  exact liftQuotientBasis L.val b v hv hT

private def familyOfQuotientBasis {R : Type*} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (b : Module.Basis (Fin n) R (MvPolynomial σ R ⧸ J)) : AffineFamily σ R n := by
  refine ⟨J, Module.Finite.of_basis b, Module.Projective.of_basis b, ?_⟩
  intro p
  let _ := Module.Free.of_basis b
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨p⟩
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Module.finrank_eq_card_basis b,
    Fintype.card_fin]
  rfl

private def familyOfTransportedBasis {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (I : Ideal B) (e : B ≃ₐ[R] MvPolynomial σ R) (b : Module.Basis (Fin n) R (B ⧸ I)) :
    AffineFamily σ R n :=
  let J := I.map e.toRingHom
  let q := Ideal.quotientEquivAlg I J e rfl
  familyOfQuotientBasis J (b.map q.toLinearEquiv)

private def tangentFibreFromLift (F : AffineFamily σ K n) (L : FiniteFlatLift F.ideal) :
    F.TangentFibre := by
  let G := familyOfTransportedBasis L.val (split).symm (tangentLiftBasis F L)
  let J := L.val.map (split).symm.toRingHom
  have hSplit : J.map (split).toRingHom = L.val :=
    Ideal.map_of_equiv (split).symm.toRingEquiv
  refine ⟨G, AffineFamily.ext ?_⟩
  change J.map (MvPolynomial.map red) = F.ideal
  rw [← fst_comp_polynomialDualAlgEquiv, ← Ideal.map_map, hSplit]
  exact L.property.1

private def tangentFibreLiftEquiv (F : AffineFamily σ K n) :
    F.TangentFibre ≃ FiniteFlatLift F.ideal where
  toFun := tangentFibreToLift F
  invFun := tangentFibreFromLift F
  left_inv G := by
    apply Subtype.ext
    apply AffineFamily.ext
    change (G.val.ideal.map (split).toRingHom).map (split).symm.toRingHom = _
    exact Ideal.map_of_equiv (split).toRingEquiv
  right_inv L := by
    apply Subtype.ext
    change (L.val.map (split).symm.toRingHom).map (split).toRingHom = _
    exact Ideal.map_of_equiv (split).symm.toRingEquiv

/-- The ideal Hom space is equivalent to first-order affine families with that
special fibre and the same length. -/
def tangentEquiv (F : AffineFamily σ K n) :
    F.TangentFibre ≃ (F.ideal →ₗ[A] A ⧸ F.ideal) :=
  (tangentFibreLiftEquiv F).trans (finiteFlatIdealLiftEquiv F.ideal)

/-- The inverse tangent correspondence gives the ideal of the specified Hom map. -/
@[simp] theorem tangentEquiv_symm_splitIdeal (F : AffineFamily σ K n)
    (φ : F.ideal →ₗ[A] A ⧸ F.ideal) :
    ((F.tangentEquiv.symm φ).val.ideal).map (split).toRingHom = idealOfHom F.ideal φ := by
  change ((idealOfHom F.ideal φ).map (split).symm.toRingHom).map (split).toRingHom = _
  exact Ideal.map_of_equiv (split).symm.toRingEquiv

/-- A first-order family is recovered as the ideal of its tangent Hom map. -/
theorem idealOfHom_tangentEquiv (F : AffineFamily σ K n) (G : F.TangentFibre) :
    idealOfHom F.ideal (F.tangentEquiv G) = G.val.ideal.map (split).toRingHom := by
  have h := F.tangentEquiv.symm_apply_apply G
  rw [← F.tangentEquiv_symm_splitIdeal, h]

end QtSelection.Geometry.AffineFamily
