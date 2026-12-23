import QtSelection.Geometry.AffineFamily
import QtSelection.Geometry.Replication.BaseChange
import QtSelection.Geometry.Replication.FiniteFree

/-!
# Horizontal pullback of finite plane families

An embedded affine family of length `n` pulls back along the plane map
`(x, y) ↦ (x^N, y)` to an embedded affine family of length `N * n`.
The operation commutes with change of coefficients and with disjoint union.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent

variable {R S : Type*} [CommRing R] [CommRing S] {N n m : ℕ}

/-- The quotient of the target by an extended ideal decomposes over the
original base as one copy of the source quotient per horizontal residue. -/
def planeQuotientResidueEquiv (hN : 0 < N) (I : Ideal (Plane R)) :
    (Plane R ⧸ I.map (horizontalMap R N).toRingHom) ≃ₗ[R] (Fin N → (Plane R ⧸ I)) := by
  let _ := horizontalScalarAlgebra R N
  let g₀ := HorizontalTarget.ringEquiv R
  letI : Algebra R (HorizontalTarget R) :=
    (g₀.symm.toRingHom.comp (C : R →+* Plane R)).toAlgebra
  let J : Ideal (HorizontalTarget R) := I.map (algebraMap (Plane R) (HorizontalTarget R))
  let J' : Ideal (Plane R) := I.map (horizontalMap R N).toRingHom
  have hC (r : R) : algebraMap (Plane R) (HorizontalTarget R) (C r) =
      HorizontalTarget.up (C r) := by
    apply HorizontalTarget.ext
    exact (horizontalScalarAlgebra_algebraMap_down R N (C r)).trans
      (horizontalMap_C R N r)
  letI : IsScalarTower R (Plane R ⧸ I) (HorizontalTarget R ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change Ideal.Quotient.mk J (HorizontalTarget.up (C r)) =
        algebraMap (Plane R ⧸ I) (HorizontalTarget R ⧸ J) (Ideal.Quotient.mk I (C r))
      rw [Ideal.Quotient.algebraMap_quotient_map_quotient, hC]
  have hJ : J' = J.map g₀.toRingHom := by
    rw [show J = I.map (algebraMap (Plane R) (HorizontalTarget R)) from rfl, Ideal.map_map]
    rfl
  let g : HorizontalTarget R ≃ₐ[R] Plane R := { __ := g₀, commutes' := fun _ ↦ rfl }
  let e : (HorizontalTarget R ⧸ J) ≃ₗ[Plane R ⧸ I] (Fin N → (Plane R ⧸ I)) :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (HorizontalTarget R) I).toLinearEquiv.trans
      ((horizontalBasis R hN).baseChange (Plane R ⧸ I)).equivFun
  exact (Ideal.quotientEquivAlg J J' g hJ).toLinearEquiv.symm.trans (e.restrictScalars R)

/-- Pull back a finite affine plane family along the horizontal power map. -/
def horizontalPullback (hN : 0 < N) (F : AffineFamily (Fin 2) R n) :
    AffineFamily (Fin 2) R (N * n) := by
  let e := (planeQuotientResidueEquiv hN F.ideal).symm
  letI : Module.Projective R (Fin N → (Plane R ⧸ F.ideal)) :=
    Module.Projective.of_equiv'
      (DFinsupp.linearEquivFunOnFintype (R := R) (M := fun _ : Fin N ↦ Plane R ⧸ F.ideal))
  refine ⟨F.ideal.map (horizontalMap R N).toRingHom, Module.Finite.equiv e,
    Module.Projective.of_equiv' e, ?_⟩
  intro p
  rw [congrFun (Module.rankAtStalk_eq_of_equiv e.symm) p, Module.rankAtStalk_pi,
    finsum_eq_sum_of_fintype]
  simp [F.rankAtStalk_eq]

@[simp] theorem horizontalPullback_ideal (hN : 0 < N) (F : AffineFamily (Fin 2) R n) :
    (horizontalPullback hN F).ideal = F.ideal.map (horizontalMap R N).toRingHom :=
  rfl

/-- Pullback by the horizontal power map commutes with change of the base ring. -/
theorem horizontalPullback_baseChange (hN : 0 < N) (f : R →+* S) (F : AffineFamily (Fin 2) R n) :
    (horizontalPullback hN F).baseChange f = horizontalPullback hN (F.baseChange f) := by
  apply AffineFamily.ext
  simp only [AffineFamily.baseChange_ideal, horizontalPullback_ideal]
  exact horizontalMap_extendIdeal_natural f N F.ideal

/-- Transporting the length of a family preserves its embedded ideal. -/
theorem cast_family_ideal {a b : ℕ} (e : a = b) (F : AffineFamily (Fin 2) R a) :
    (e ▸ F : AffineFamily (Fin 2) R b).ideal = F.ideal := by
  cases e
  rfl

/-- The monomial family of a Young diagram, using its standard monomial basis. -/
def diagramAffineFamily (R : Type*) [CommRing R] (μ : YoungDiagram) :
    AffineFamily (Fin 2) R μ.card where
  ideal := diagramIdeal R μ
  finite_quotient := Module.Finite.of_basis (standardMonomialBasis R μ)
  projective_quotient := Module.Projective.of_basis (standardMonomialBasis R μ)
  rankAtStalk_eq p := by
    let _ := Module.Free.of_basis (standardMonomialBasis R μ)
    have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨p⟩
    rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, finrank_diagramQuotient]
    rfl

end QtSelection.Geometry.Replication
