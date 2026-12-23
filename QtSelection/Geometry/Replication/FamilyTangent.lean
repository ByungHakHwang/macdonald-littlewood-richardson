import QtSelection.Geometry.IdealTangent.FiniteFree
import QtSelection.Geometry.Replication.AffineFamily
import QtSelection.Geometry.Replication.TangentLift

/-!
# Horizontal pullback of a plane tangent family

The residue-zero map on the diagram ideal Hom space is the derivative of
horizontal pullback on actual embedded finite affine families.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent TrivSqZeroExt DualPolynomial
open scoped QtSelection.Geometry

variable (k : Type*) [CommRing k]

local notation "A" => Plane k
local notation "Aε" => Plane (DualNumber k)

/-- Coefficient splitting intertwines the horizontal map on the polynomial
ring over dual numbers with the map on the two polynomial components. -/
theorem splitDualCoefficients_horizontal (N : ℕ) :
    splitDualCoefficients.comp (horizontalMap (DualNumber k) N).toRingHom =
      (horizontalDualMap k N).comp (splitDualCoefficients : Aε →+* DualNumber A) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [horizontalDualMap]
  · intro i
    fin_cases i
    · change splitDualCoefficients (horizontalMap (DualNumber k) N (X 0)) =
        horizontalDualMap k N (splitDualCoefficients (X 0 : Aε))
      rw [horizontalMap_X_zero, map_pow, splitDualCoefficients_X]
      apply TrivSqZeroExt.ext <;> simp [horizontalDualMap]
    · change splitDualCoefficients (horizontalMap (DualNumber k) N (X 1)) =
        horizontalDualMap k N (splitDualCoefficients (X 1 : Aε))
      rw [horizontalMap_X_one, splitDualCoefficients_X]
      apply TrivSqZeroExt.ext <;> simp [horizontalDualMap]

private def planeDualAlgEquiv : Aε ≃ₐ[DualNumber k] DualNumber A where
  __ := polynomialDualEquiv
  commutes' c := by
    change splitDualCoefficients (C c : Aε) = dualScalarMap c
    rw [splitDualCoefficients_C]
    apply TrivSqZeroExt.ext <;>
      simp [dualScalarMap, DualNumber.lift_apply_apply, TrivSqZeroExt.algebraMap_eq_inl']

variable (μ : YoungDiagram)

local notation "I" => diagramIdeal k μ
local notation "T" => I →ₗ[A] (A ⧸ I)

/-- The embedded length-`|μ|` deformation determined by a tangent map. -/
def tangentAffineFamily (φ : T) : AffineFamily (Fin 2) (DualNumber k) μ.card := by
  let L := idealOfHom I φ
  let e := (planeDualAlgEquiv k).symm
  let J := L.map e.toRingHom
  let eQ := Ideal.quotientEquivAlg L J e rfl
  let b := liftQuotientBasis L (standardMonomialBasis k μ)
    (fun c ↦ monomial (cellExponent c.1) 1) (fun c ↦ (standardMonomialBasis_apply k μ c).symm)
    (IsTangentLift.idealOfHom I φ)
  let b' := b.map eQ.toLinearEquiv
  refine ⟨J, Module.Finite.of_basis b', Module.Projective.of_basis b', ?_⟩
  intro p
  let _ := Module.Free.of_basis b'
  have : Nontrivial (DualNumber k) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨p⟩
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Module.finrank_eq_card_basis b']
  exact Fintype.card_ofFinset μ.cells (fun _ ↦ Iff.rfl)

@[simp] theorem tangentAffineFamily_splitIdeal (φ : T) :
    (tangentAffineFamily k μ φ).ideal.map splitDualCoefficients = idealOfHom I φ := by
  change ((idealOfHom I φ).map (planeDualAlgEquiv k).symm.toRingHom).map
    (planeDualAlgEquiv k).toRingHom = _
  exact Ideal.map_of_equiv (planeDualAlgEquiv k).symm.toRingEquiv

/-- The special fiber of the tangent family is its monomial diagram family. -/
theorem tangentAffineFamily_specialFiber (φ : T) :
    (tangentAffineFamily k μ φ).baseChange (fstHom k k k).toRingHom = diagramAffineFamily k μ := by
  apply AffineFamily.ext
  rw [AffineFamily.baseChange_ideal, show MvPolynomial.map (σ := Fin 2) (fstHom k k k).toRingHom =
      (fstHom A A A).toRingHom.comp splitDualCoefficients from
    RingHom.ext fun p ↦ (splitDualCoefficients_fst p).symm, ← Ideal.map_map,
    tangentAffineFamily_splitIdeal, (IsTangentLift.idealOfHom I φ).map_fst_eq]
  rfl

/-- The family pullback sends the deformation with tangent map `φ` to the
deformation with tangent map in the residue-zero summand. -/
theorem horizontalPullback_tangentAffineFamily [IsDomain k] {N : ℕ} (hN : 0 < N) (φ : T) :
    ((card_stretch N μ).symm ▸ horizontalPullback hN (tangentAffineFamily k μ φ) :
        AffineFamily (Fin 2) (DualNumber k) (stretch N μ).card) =
      tangentAffineFamily k (stretch N μ) (tangentPullback k μ hN φ) := by
  apply AffineFamily.ext
  rw [cast_family_ideal, horizontalPullback_ideal]
  let e : Aε ≃+* DualNumber A := polynomialDualEquiv
  let L := (tangentAffineFamily k μ φ).ideal.map (horizontalMap (DualNumber k) N).toRingHom
  let M := (tangentAffineFamily k (stretch N μ) (tangentPullback k μ hN φ)).ideal
  change L = M
  have h : L.map e.toRingHom = M.map e.toRingHom := by
    change (((tangentAffineFamily k μ φ).ideal.map (horizontalMap (DualNumber k) N).toRingHom).map
        splitDualCoefficients) =
      (tangentAffineFamily k (stretch N μ) (tangentPullback k μ hN φ)).ideal.map splitDualCoefficients
    rw [Ideal.map_map, splitDualCoefficients_horizontal, ← Ideal.map_map,
      tangentAffineFamily_splitIdeal, tangentAffineFamily_splitIdeal, horizontalDualMap_idealOfHom]
  have hL : (L.map e.toRingHom).map e.symm.toRingHom = L := Ideal.map_of_equiv e
  have hM : (M.map e.toRingHom).map e.symm.toRingHom = M := Ideal.map_of_equiv e
  exact hL.symm.trans ((congrArg (Ideal.map e.symm.toRingHom) h).trans hM)

end QtSelection.Geometry.Replication
