import QtSelection.Geometry.Canonical.TopExteriorCoordinate
import QtSelection.Geometry.MonomialChart.Representable.Overlap

/-!
# The overlap determinant as a change of exterior frame
-/

noncomputable section

open Module

namespace QtSelection.Geometry.MonomialChart.Representable

open Canonical QuadraticChart

set_option quotPrecheck false

variable {S R ι : Type*} [CommRing S] [CommRing R] [Algebra S R] [Fintype ι] [DecidableEq ι]
  (w v : ι → ℕ × ℕ) (f : CoordinateRing S w →ₐ[S] R)

local notation "I" => (homEquivChartIdeal f).val
local notation "b" => (homEquivChartIdeal f).basis

/-- Applying the first monomial frame to the wedge of the second set of
monomials gives the determinant defining the overlap. -/
theorem chartIdeal_basis_det_monomials :
    (b).det (fun i ↦ Ideal.Quotient.mk I (word (v i))) = f (overlapDeterminant S w v) := by
  let P := pointOfHom f
  let B := Pi.basisFun R ι
  let e := P.toOperators.quotientEquiv
  have hb : (b) = B.map e.symm := by
    ext i
    rw [ChartIdeal.basis_apply]
    change Ideal.Quotient.mk P.toOperators.ideal (word (w i)) = e.symm (B i)
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, Operators.quotientEquiv_mk, Operators.orbit_word]
  rw [eval_overlapDeterminant, Basis.det_apply]
  congr 1
  ext i j
  change (b).repr (Ideal.Quotient.mk I (word (v j))) i = (P.transitionMatrix v) i j
  rw [hb]
  change B.repr (P.toOperators.quotientEquiv (Ideal.Quotient.mk P.toOperators.ideal (word (v j)))) i = _
  rw [MatrixPoint.quotientEquiv_mk_word, Pi.basisFun_repr]
  rfl

variable {n : ℕ} (l : ι ≃ Fin n) (g : CoordinateRing S v →ₐ[S] R)

local notation "J" => (homEquivChartIdeal g).val
local notation "c" => (homEquivChartIdeal g).basis
local notation "A" => topExteriorCoordinate ((b).reindex l)
local notation "B" => topExteriorCoordinate ((c).reindex l)
local notation "δ" => f (overlapDeterminant S w v)

/-- The determinant comparison carrying the wedge of the second chart's
basis to the wedge of the same monomial classes in the first quotient. -/
def chartIdealDeterminantTransition :
    (⋀[R]^n (Plane (R := R) ⧸ J)) →ₗ[R] (⋀[R]^n (Plane (R := R) ⧸ I)) :=
  (A).symm.toLinearMap.comp ((δ) • (B).toLinearMap)

local notation "tMap" => chartIdealDeterminantTransition w v f l g

/-- In the two monomial frames the determinant comparison is multiplication
by the transition determinant. -/
theorem chartIdeal_topExteriorCoordinate_overlap (z : ⋀[R]^n (Plane (R := R) ⧸ J)) :
    (A) ((tMap) z) = (δ) * (B) z :=
  (A).apply_symm_apply _

/-- The determinant comparison gives the specified monomial wedge in the
first quotient. In particular, when the ideals agree, it is the comparison
induced by equality of quotients. -/
theorem chartIdealDeterminantTransition_ιMulti_basis :
    (tMap) (exteriorPower.ιMulti R n ((c).reindex l)) =
      exteriorPower.ιMulti R n (fun i ↦ Ideal.Quotient.mk I (word (v (l.symm i)))) := by
  apply (A).injective
  rw [chartIdeal_topExteriorCoordinate_overlap, topExteriorCoordinate_ιMulti, Basis.det_self, mul_one,
    topExteriorCoordinate_ιMulti, Basis.det_reindex]
  have h : (fun i ↦ Ideal.Quotient.mk I (word (v (l.symm i)))) ∘ l =
      fun i ↦ Ideal.Quotient.mk I (word (v i)) := by
    funext i
    rw [Function.comp_apply, Equiv.symm_apply_apply]
  rw [h]
  exact (chartIdeal_basis_det_monomials w v f).symm

end QtSelection.Geometry.MonomialChart.Representable
