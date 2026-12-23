import QtSelection.Geometry.MonomialChart.Representable.OverlapDeterminantFrame

/-!
# Transport of the determinant along the common quotient algebra
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable

open Canonical QuadraticChart

set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {S R ι : Type*} [CommRing S] [CommRing R] [Algebra S R] [Fintype ι] [DecidableEq ι]
  (w v : ι → ℕ × ℕ) (f : CoordinateRing S w →ₐ[S] R) (g : CoordinateRing S v →ₐ[S] R)
  {n : ℕ} (l : ι ≃ Fin n)

local notation "I" => (homEquivChartIdeal f).val
local notation "J" => (homEquivChartIdeal g).val
local notation "Q₁" => (Plane (R := R) ⧸ I)
local notation "Q₂" => (Plane (R := R) ⧸ J)
local notation "m" => chartIdealDeterminantTransition w v f l g

/-- The frame comparison is the exterior power of any quotient map
that carries the second chart's basis monomials to their common classes. -/
theorem chartIdealDeterminantTransition_eq_exteriorMap_of_basis (e : Q₂ →ₗ[R] Q₁)
    (he : ∀ i, e ((homEquivChartIdeal g).basis i) = Ideal.Quotient.mk I (word (v i))) :
    (m) = exteriorPower.map n e := by
  let c := (homEquivChartIdeal g).basis.reindex l
  let t := exteriorPower.ιMulti R n c
  let L := topExteriorCoordinate c
  have ht : L t = 1 := (topExteriorCoordinate_ιMulti c c).trans c.det_self
  have hc : e ∘ c = fun i ↦ Ideal.Quotient.mk I (word (v (l.symm i))) := by
    funext i
    exact congrArg e (Module.Basis.reindex_apply _ _ _ : c i = (homEquivChartIdeal g).basis (l.symm i)) |>.trans
      (he (l.symm i))
  have h0 : (m) t = exteriorPower.map n e t := by
    rw [show t = exteriorPower.ιMulti R n c from rfl, exteriorPower.map_apply_ιMulti, hc]
    exact chartIdealDeterminantTransition_ιMulti_basis w v f l g
  apply LinearMap.ext
  intro z
  have hz : z = L z • t := by
    apply L.injective
    rw [map_smul, ht, smul_eq_mul, mul_one]
  exact ((congrArg (m) hz).trans (map_smul (m) (L z) t)).trans ((congrArg (L z • ·) h0).trans
    ((congrArg (exteriorPower.map n e) hz).trans (map_smul (exteriorPower.map n e) (L z) t)).symm)

/-- On an actual overlap the monomial frame comparison is the top
exterior power of the canonical identification of the quotient algebras. -/
theorem chartIdealDeterminantTransition_eq_exteriorMap (h : J = I) :
    let e : Q₂ ≃ₐ[R] Q₁ := Ideal.quotientEquivAlgOfEq R («I» := J) («J» := I) h
    (m) = exteriorPower.map n e.toLinearMap := by
  intro e
  apply chartIdealDeterminantTransition_eq_exteriorMap_of_basis
  intro i
  rw [ChartIdeal.basis_apply]
  exact Ideal.quotientEquivAlgOfEq_mk R h _

end QtSelection.Geometry.MonomialChart.Representable
