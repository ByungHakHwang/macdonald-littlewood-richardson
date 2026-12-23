import QtSelection.Geometry.Replication.NamedFamilyTangent
import QtSelection.Geometry.MonomialTangent.TraceBridge.ChartDerivation
import QtSelection.Geometry.MonomialTangent.TraceBridgeDiagram
import QtSelection.Geometry.IdealTangent.Transport

/-!
# Chart derivations at a diagram point

A chart derivation at an embedded diagram determines the unnamed ideal
tangent. The corresponding named dual-number families agree as embedded
families, including when their length has been reindexed.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent RowPolynomials TrivSqZeroExt DualPolynomial TraceBridge
open MonomialChart.Representable
open QuadraticChart (PlaneVar)

section Transport

variable {K B C : Type*} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
variable (a : B ≃ₐ[K] C) (I : Ideal B)

private def tangentRenameAt (J : Ideal C) (hJ : J = (I).map a.toRingHom) :
    (J →ₗ[C] C ⧸ J) ≃ₗ[K] (I →ₗ[B] B ⧸ I) :=
  transportRenamedIdealTangent a I J hJ

private theorem tangentTransportEquiv_at_rename (φ : I →ₗ[B] B ⧸ I) (p : I) :
    tangentTransportEquiv a I φ ⟨a p, Ideal.mem_map_of_mem a.toRingHom p.prop⟩ =
      Ideal.quotientEquivAlg I (I.map a.toRingHom) a rfl (φ p) := by
  change Ideal.quotientEquivAlg I (I.map a.toRingHom) a rfl
    (φ ⟨a.symm (a p), _⟩) = _
  have h : (⟨a.symm (a p), by simpa only [AlgEquiv.symm_apply_apply] using p.prop⟩ : I) = p :=
    Subtype.ext (a.symm_apply_apply p)
  rw [h]

private theorem map_idealOfHom_tangentTransport (φ : I →ₗ[B] B ⧸ I) :
    (idealOfHom I φ).map (dualNumberCongr a.toRingEquiv).toRingHom =
      idealOfHom (I.map a.toRingHom) (tangentTransportEquiv a I φ) := by
  apply SetLike.ext
  intro w
  obtain ⟨z, rfl⟩ := (dualNumberCongr a.toRingEquiv).surjective w
  have hMap : dualNumberCongr a.toRingEquiv z ∈
      (idealOfHom I φ).map (dualNumberCongr a.toRingEquiv).toRingHom ↔ z ∈ idealOfHom I φ :=
    Ideal.apply_mem_of_equiv_iff (f := dualNumberCongr a.toRingEquiv)
  rw [hMap]
  constructor
  · intro hz
    obtain ⟨hp, hq⟩ := (mem_idealOfHom_iff φ z).mp hz
    refine (mem_idealOfHom_iff _ _).mpr ⟨Ideal.mem_map_of_mem a.toRingHom hp, ?_⟩
    change Ideal.Quotient.mk (I.map a.toRingHom) (a z.snd) =
      -(tangentTransportEquiv a I φ ⟨a z.fst, _⟩)
    rw [tangentTransportEquiv_at_rename a I φ ⟨z.fst, hp⟩, ← map_neg, ← hq]
    rfl
  · intro hz
    obtain ⟨hp, hq⟩ := (mem_idealOfHom_iff _ _).mp hz
    have hp' : z.fst ∈ I := (Ideal.apply_mem_of_equiv_iff (f := a.toRingEquiv)).mp hp
    refine (mem_idealOfHom_iff φ z).mpr ⟨hp', ?_⟩
    apply (Ideal.quotientEquivAlg I (I.map a.toRingHom) a rfl).injective
    rw [map_neg]
    change Ideal.Quotient.mk (I.map a.toRingHom) (a z.snd) =
      -Ideal.quotientEquivAlg I (I.map a.toRingHom) a rfl (φ ⟨z.fst, hp'⟩)
    rw [← tangentTransportEquiv_at_rename a I φ ⟨z.fst, hp'⟩]
    exact hq

private theorem map_idealOfHom_tangentRenameAt (J : Ideal C) (hJ : J = (I).map a.toRingHom)
    (φ : J →ₗ[C] C ⧸ J) :
    (idealOfHom I (tangentRenameAt a I J hJ φ)).map (dualNumberCongr a.toRingEquiv).toRingHom =
      idealOfHom J φ := by
  subst J
  rw [map_idealOfHom_tangentTransport, tangentRenameAt]
  congr 1
  exact (tangentTransportEquiv a I).apply_symm_apply φ

end Transport

private theorem idealMap_injective_of_equiv {B C : Type*} [CommRing B] [CommRing C]
    (g : B ≃+* C) : Function.Injective (Ideal.map g.toRingHom) := by
  intro I J h
  have H := congrArg (Ideal.map g.symm.toRingHom) h
  have hMap (L : Ideal B) : (L.map g.toRingHom).map g.symm.toRingHom = L := Ideal.map_of_equiv g
  rw [hMap, hMap] at H
  exact H

section Diagram

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {w : ι → ℕ × ℕ}
variable (μ : YoungDiagram) (e : CoordinateRing K w →ₐ[K] K)

local notation "I" => diagramIdeal K μ
local notation "J" => MonomialChart.Operators.ideal (MatrixPoint.toOperators (pointOfHom e))
local notation "a" => namedPlaneEquiv K
local notation "split" => polynomialDualAlgEquiv (σ := PlaneVar) (R := K)

private theorem splitDualCoefficients_namedPlane :
    (splitDualCoefficients (σ := PlaneVar) (K := K)).comp
        (namedPlaneEquiv (DualNumber K)).toRingHom =
      (dualNumberCongr (a).toRingEquiv).toRingHom.comp
        (splitDualCoefficients (σ := Fin 2) (K := K)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change splitDualCoefficients (namedPlaneEquiv (DualNumber K) (MvPolynomial.C c)) =
      dualNumberCongr (a).toRingEquiv (splitDualCoefficients (MvPolynomial.C c))
    rw [show namedPlaneEquiv (DualNumber K) (MvPolynomial.C c) = MvPolynomial.C c from
      (namedPlaneEquiv (DualNumber K)).commutes c, splitDualCoefficients_C,
      splitDualCoefficients_C]
    apply TrivSqZeroExt.ext
    · exact ((a).commutes c.fst).symm
    · exact ((a).commutes c.snd).symm
  · intro i
    fin_cases i
    · change splitDualCoefficients (namedPlaneEquiv (DualNumber K) (X (0 : Fin 2))) =
        dualNumberCongr (a).toRingEquiv (splitDualCoefficients (X (0 : Fin 2)))
      rw [namedPlaneEquiv_X_zero, splitDualCoefficients_X, splitDualCoefficients_X]
      exact TrivSqZeroExt.ext (namedPlaneEquiv_X_zero (R := K)).symm (map_zero (a)).symm
    · change splitDualCoefficients (namedPlaneEquiv (DualNumber K) (X (1 : Fin 2))) =
        dualNumberCongr (a).toRingEquiv (splitDualCoefficients (X (1 : Fin 2)))
      rw [namedPlaneEquiv_X_one, splitDualCoefficients_X, splitDualCoefficients_X]
      exact TrivSqZeroExt.ext (namedPlaneEquiv_X_one (R := K)).symm (map_zero (a)).symm

/-- Chart derivations are exactly the ideal tangents in the indexed plane coordinates. -/
def namedDiagramChartDerivationEquiv (he : J = (I).map (a).toRingHom) :
    PointDerivation e ≃ₗ[K] (I →ₗ[Plane K] Plane K ⧸ I) :=
  (chartDerivationIdealTangentEquiv e).trans (tangentRenameAt a I J he)

theorem namedDiagramChartDerivationEquiv_apply_transport (he : J = (I).map (a).toRingHom)
    (d : PointDerivation e) : namedDiagramChartDerivationEquiv μ e he d =
      transportRenamedIdealTangent a I J he (chartDerivationIdealTangentEquiv e d) := rfl

private theorem cast_named_chart_family_ideal (p q : ℕ) (h : p = q)
    (F : AffineFamily PlaneVar (DualNumber K) p) :
    (h ▸ F : AffineFamily PlaneVar (DualNumber K) q).ideal = F.ideal := by
  subst q
  rfl

/-- The embedded named dual-number family determines its ideal tangent. -/
theorem namedTangentAffineFamily_injective_at_diagram :
    Function.Injective (namedTangentAffineFamily K μ) := by
  intro d d' h
  have hI := congrArg AffineFamily.ideal h
  rw [namedTangentAffineFamily_ideal, namedTangentAffineFamily_ideal] at hI
  have hA := idealMap_injective_of_equiv (namedPlaneEquiv (DualNumber K)).toRingEquiv hI
  let splitI := polynomialDualAlgEquiv (σ := Fin 2) (R := K)
  have hB := congrArg (Ideal.map splitI.toRingHom) hA
  change (tangentAffineFamily K μ d).ideal.map splitDualCoefficients =
    (tangentAffineFamily K μ d').ideal.map splitDualCoefficients at hB
  rw [tangentAffineFamily_splitIdeal, tangentAffineFamily_splitIdeal] at hB
  exact (tangentLiftEquiv I).symm.injective (Subtype.ext hB)

/-- The chart lift obtained from a derivation represents the named
dual-number deformation of its transported ideal tangent. -/
theorem chartAffineFamily_dualPointOfDerivation_eq_namedTangent
    (he : J = (I).map (a).toRingHom) (d : PointDerivation e)
    {n : ℕ} (hi : Fintype.card ι = n) (hμ : μ.card = n) :
    chartAffineFamily (dualPointOfDerivation e d) hi =
      (hμ ▸ namedTangentAffineFamily K μ (namedDiagramChartDerivationEquiv μ e he d) :
        AffineFamily PlaneVar (DualNumber K) n) := by
  let φ := namedDiagramChartDerivationEquiv μ e he d
  apply AffineFamily.ext
  apply idealMap_injective_of_equiv (split).toRingEquiv
  rw [cast_named_chart_family_ideal, namedTangentAffineFamily_ideal, Ideal.map_map]
  change (pointOfHom (dualPointOfDerivation e d)).toOperators.ideal.map (split).toRingHom =
    (tangentAffineFamily K μ φ).ideal.map
      ((splitDualCoefficients (σ := PlaneVar) (K := K)).comp
        (namedPlaneEquiv (DualNumber K)).toRingHom)
  rw [splitDualCoefficients_namedPlane, ← Ideal.map_map, tangentAffineFamily_splitIdeal,
    ← idealOfHom_chartDerivationToIdealTangent e d]
  exact (map_idealOfHom_tangentRenameAt a I J he (chartDerivationToIdealTangent e d)).symm

end Diagram

end QtSelection.Geometry.Replication
