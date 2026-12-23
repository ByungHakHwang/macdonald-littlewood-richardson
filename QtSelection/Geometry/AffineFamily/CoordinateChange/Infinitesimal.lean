import QtSelection.Geometry.AffineFamily.CoordinateChange
import QtSelection.Geometry.IdealTangent.AffineFamily
import QtSelection.Geometry.IdealTangent.InfinitesimalAction

/-!
# Infinitesimal polynomial coordinate changes

The automorphism given by a derivation acts over the dual numbers of the
base ring. It fixes the special fibre and subtracts the projected
restriction of the derivation from the tangent homomorphism.
-/

noncomputable section

open TrivSqZeroExt
open scoped QtSelection.Geometry

namespace QtSelection.Geometry

open DualPolynomial

section Automorphism

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]

/-- The infinitesimal automorphism with its dual scalar algebra structure. -/
def derivationAutomorphismOverDual (D : Derivation K B B) :
    DualNumber B ≃ₐ[DualNumber K] DualNumber B where
  __ := (derivationAutomorphism D).toRingEquiv
  commutes' c := by
    change derivationAutomorphism D (dualScalarMap c) = dualScalarMap c
    exact DFunLike.congr_fun (derivationAutomorphism_comp_dualScalarMap D) c

end Automorphism

section Polynomial

variable {σ K : Type*} [CommRing K]

local notation "A" => MvPolynomial σ K
local notation "Aε" => MvPolynomial σ (DualNumber K)
local notation "split" => polynomialDualAlgEquiv (σ := σ) (R := K)
local notation "red" => AlgHom.toRingHom (fstHom K K K)

/-- The polynomial coordinate change given by (1 + arepsilon D). -/
def derivationPolynomialAutomorphism (D : Derivation K A A) : Aε ≃ₐ[DualNumber K] Aε :=
  ((split).trans (derivationAutomorphismOverDual D)).trans (split).symm

@[simp] theorem split_derivationPolynomialAutomorphism (D : Derivation K A A) (p : Aε) :
    split (derivationPolynomialAutomorphism D p) = derivationAutomorphism D (split p) := by
  change split ((split).symm (derivationAutomorphism D (split p))) = _
  exact (split).apply_symm_apply _

/-- The coordinate change commutes with collecting dual coefficients. -/
theorem polynomialDualAlgEquiv_comp_derivationPolynomialAutomorphism (D : Derivation K A A) :
    (split).toRingHom.comp (derivationPolynomialAutomorphism D).toRingHom =
      (derivationAutomorphism D).toRingHom.comp (split).toRingHom :=
  RingHom.ext (split_derivationPolynomialAutomorphism D)

/-- Reducing the coordinate change modulo the infinitesimal leaves a polynomial unchanged. -/
@[simp] theorem reduce_derivationPolynomialAutomorphism (D : Derivation K A A) (p : Aε) :
    MvPolynomial.map red (derivationPolynomialAutomorphism D p) = MvPolynomial.map red p := by
  simp only [← splitDualCoefficients_fst]
  change (split (derivationPolynomialAutomorphism D p)).fst = (split p).fst
  rw [split_derivationPolynomialAutomorphism, derivationAutomorphism_fst]

theorem reduce_comp_derivationPolynomialAutomorphism (D : Derivation K A A) :
    (MvPolynomial.map red).comp (derivationPolynomialAutomorphism D).toRingHom =
      MvPolynomial.map red :=
  RingHom.ext (reduce_derivationPolynomialAutomorphism D)

namespace AffineFamily

/-- The coordinate change induced by a derivation fixes the special fibre of a family. -/
@[simp] theorem coordinateChange_derivationPolynomialAutomorphism_specialFibre {n : ℕ}
    (G : AffineFamily σ (DualNumber K) n) (D : Derivation K A A) :
    (G.coordinateChange (derivationPolynomialAutomorphism D)).baseChange red = G.baseChange red := by
  apply AffineFamily.ext
  rw [baseChange_ideal, coordinateChange_ideal, baseChange_ideal, Ideal.map_map]
  exact congrArg (Ideal.map · G.ideal) (reduce_comp_derivationPolynomialAutomorphism D)

end AffineFamily

end Polynomial

namespace AffineFamily

variable {σ K : Type*} [Field K] {n : ℕ}

local notation "A" => MvPolynomial σ K

/-- The derivation coordinate change viewed as an operation on a fixed tangent fibre. -/
def tangentFibreDerivationCoordinateChange (F : AffineFamily σ K n) (D : Derivation K A A)
    (G : F.TangentFibre) : F.TangentFibre :=
  ⟨G.val.coordinateChange (derivationPolynomialAutomorphism D),
    (G.val.coordinateChange_derivationPolynomialAutomorphism_specialFibre D).trans G.property⟩

@[simp] theorem tangentFibreDerivationCoordinateChange_val (F : AffineFamily σ K n)
    (D : Derivation K A A) (G : F.TangentFibre) :
    (F.tangentFibreDerivationCoordinateChange D G).val =
      G.val.coordinateChange (derivationPolynomialAutomorphism D) :=
  rfl

/-- With the signed ideal-to-quotient convention, the coordinate change subtracts
the projected restriction of the derivation from the tangent homomorphism. -/
theorem tangentEquiv_tangentFibreDerivationCoordinateChange (F : AffineFamily σ K n)
    (D : Derivation K A A) (G : F.TangentFibre) :
    F.tangentEquiv (F.tangentFibreDerivationCoordinateChange D G) =
      F.tangentEquiv G - derivationIdealHom D F.ideal := by
  apply (tangentLiftEquiv F.ideal).symm.injective
  apply Subtype.ext
  change idealOfHom F.ideal (F.tangentEquiv (F.tangentFibreDerivationCoordinateChange D G)) =
    idealOfHom F.ideal (F.tangentEquiv G - derivationIdealHom D F.ideal)
  rw [F.idealOfHom_tangentEquiv, tangentFibreDerivationCoordinateChange_val, coordinateChange_ideal,
    Ideal.map_map, polynomialDualAlgEquiv_comp_derivationPolynomialAutomorphism, ← Ideal.map_map,
    ← F.idealOfHom_tangentEquiv G, map_derivationAutomorphism_idealOfHom]

/-- In the inverse tangent correspondence, subtracting the derivation is given
by the explicit polynomial coordinate change on families. -/
theorem tangentEquiv_symm_sub_derivationIdealHom (F : AffineFamily σ K n)
    (D : Derivation K A A) (φ : F.ideal →ₗ[A] A ⧸ F.ideal) :
    (F.tangentEquiv.symm (φ - derivationIdealHom D F.ideal)).val =
      (F.tangentEquiv.symm φ).val.coordinateChange (derivationPolynomialAutomorphism D) := by
  have h := F.tangentEquiv_tangentFibreDerivationCoordinateChange D (F.tangentEquiv.symm φ)
  rw [Equiv.apply_symm_apply] at h
  exact congrArg Subtype.val ((F.tangentEquiv.symm_apply_eq.mpr h.symm))

end AffineFamily

end QtSelection.Geometry
