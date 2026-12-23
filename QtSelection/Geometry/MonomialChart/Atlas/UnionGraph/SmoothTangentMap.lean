import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothTangentIsotropy
import QtSelection.Geometry.MonomialTangent.TraceBridge.ChartTraceDerivation
import QtSelection.Geometry.MonomialTangent.TraceBridge.TensorPointDerivation
import QtSelection.Geometry.SignedTriplePairing

/-!
# The differential of affine charts in the graph closure

At a point of an affine chart of the actual graph closure, the three
restricted derivations are the three components of the tangent map into
the Hilbert product. The closed immersion of the graph makes this map
injective. Its image is isotropic on a standard smooth chart.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TrivSqZeroExt

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable TraceBridge

universe u

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m} {F : FerrersIndex.{u} (n + m)}
variable (f : CoordinateRing K (ferrersWords D) →ₐ[K] R)
variable (g : CoordinateRing K (ferrersWords E) →ₐ[K] R)
variable (k : CoordinateRing K (ferrersWords F) →ₐ[K] R)
variable (e : R →ₐ[K] K)

/-- The product of the derivation tangent spaces of the three ambient graph charts. -/
abbrev unionGraphChartAmbientTangent :=
  (PointDerivation (e.comp f) × PointDerivation (e.comp g)) × PointDerivation (e.comp k)

/-- In the given charts the derivative of the graph immersion is restriction
to the three chart coordinate rings. -/
def unionGraphChartTangentMap :
    PointDerivation e →ₗ[K] unionGraphChartAmbientTangent f g k e :=
  ((restrictPointDerivation e f).prod (restrictPointDerivation e g)).prod
    (restrictPointDerivation e k)

@[simp] theorem unionGraphChartTangentMap_apply (d : PointDerivation e) :
    unionGraphChartTangentMap f g k e d =
      ((restrictPointDerivation e f d, restrictPointDerivation e g d),
        restrictPointDerivation e k d) := rfl

/-- The ambient signed trace pairing in the three charts. -/
def unionGraphChartSignedPairing :
    LinearMap.BilinForm K (unionGraphChartAmbientTangent f g k e) :=
  signedTriplePairing (K := K) (V := PointDerivation (e.comp f))
    (W := PointDerivation (e.comp g)) (U := PointDerivation (e.comp k))
    (pointedChartTraceForm (e.comp f)) (pointedChartTraceForm (e.comp g))
    (pointedChartTraceForm (e.comp k))

private theorem dualPointOfDerivation_restrictPointDerivation
    {A : Type u} [CommRing A] [Algebra K A] (b : A →ₐ[K] R) (d : PointDerivation e) :
    dualPointOfDerivation (e.comp b) (restrictPointDerivation e b d) =
      (dualPointOfDerivation e d).comp b := by
  apply AlgHom.ext
  intro r
  apply TrivSqZeroExt.ext <;> rfl

variable (a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm h) [hOpen : IsOpenImmersion a]
variable (ha : a ≫ (globalUnionGraphMap K hn hm h).imageι =
  familyTriplePoint (S := K) hn hm h (chartAffineFamily f (by simp))
    (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp)))

include hOpen ha in
/-- The three components of the immersion differential determine the
derivation on the graph chart. -/
theorem unionGraphChartTangentMap_injective :
    Function.Injective (unionGraphChartTangentMap f g k e) := by
  intro d d' he
  let p := dualPointOfDerivation e d
  let q := dualPointOfDerivation e d'
  have hL : p.comp f = q.comp f := by
    change (dualPointOfDerivation e d).comp f = (dualPointOfDerivation e d').comp f
    rw [← dualPointOfDerivation_restrictPointDerivation e f d,
      ← dualPointOfDerivation_restrictPointDerivation e f d']
    exact congrArg (dualPointOfDerivation (e.comp f)) (congrArg (fun x ↦ x.1.1) he)
  have hR : p.comp g = q.comp g := by
    change (dualPointOfDerivation e d).comp g = (dualPointOfDerivation e d').comp g
    rw [← dualPointOfDerivation_restrictPointDerivation e g d,
      ← dualPointOfDerivation_restrictPointDerivation e g d']
    exact congrArg (dualPointOfDerivation (e.comp g)) (congrArg (fun x ↦ x.1.2) he)
  have hO : p.comp k = q.comp k := by
    change (dualPointOfDerivation e d).comp k = (dualPointOfDerivation e d').comp k
    rw [← dualPointOfDerivation_restrictPointDerivation e k d,
      ← dualPointOfDerivation_restrictPointDerivation e k d']
    exact congrArg (dualPointOfDerivation (e.comp k)) (congrArg (fun x ↦ x.2) he)
  let G := globalUnionGraphMap K hn hm h
  obtain ⟨_, hf⟩ := ferrersWords_hasOne hn D
  obtain ⟨_, hg⟩ := ferrersWords_hasOne hm E
  obtain ⟨_, hk⟩ := ferrersWords_hasOne h F
  have natural (b : R →ₐ[K] DualNumber K) :
      Spec.map (CommRingCat.ofHom (R := R) (S := DualNumber K) b.toRingHom) ≫ (a ≫ G.imageι) =
        familyTriplePoint (S := K) hn hm h (chartAffineFamily (b.comp f) (by simp))
          (chartAffineFamily (b.comp g) (by simp)) (chartAffineFamily (b.comp k) (by simp)) := by
    rw [ha, chartAffineFamily_comp b f _ hf, chartAffineFamily_comp b g _ hg,
      chartAffineFamily_comp b k _ hk]
    exact (familyTriplePoint_natural hn hm h _ _ _ b).symm
  have hSpec :
      Spec.map (CommRingCat.ofHom (R := R) (S := DualNumber K) p.toRingHom) =
        Spec.map (CommRingCat.ofHom (R := R) (S := DualNumber K) q.toRingHom) := by
    apply (cancel_mono (a ≫ G.imageι)).mp
    rw [natural p, natural q, hL, hR, hO]
  apply (pointDerivationEquivDualLifts e).injective
  apply Subtype.ext
  exact AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec))

include hOpen ha in
/-- The image of the derivative of a smooth graph chart is isotropic for
the exact signed regular trace form. -/
theorem unionGraphChartTangentMap_range_le_orthogonal [IsReduced R] [Algebra.IsStandardSmooth K R] :
    LinearMap.range (unionGraphChartTangentMap f g k e) ≤
      (unionGraphChartSignedPairing f g k e).orthogonal (LinearMap.range (unionGraphChartTangentMap f g k e)) := by
  rintro _ ⟨d, rfl⟩
  refine LinearMap.BilinForm.mem_orthogonal_iff.mpr ?_
  rintro _ ⟨d', rfl⟩
  let p := dualPointOfDerivation e d'
  let q := dualPointOfDerivation e d
  have hTrace := signed_traceForm_eq_zero_on_unionGraphClosure hn hm h a f g k ha e p q
    (dualPointOfDerivation_reduces e d') (dualPointOfDerivation_reduces e d)
  simpa only [unionGraphChartSignedPairing, signedTriplePairing_apply, unionGraphChartTangentMap_apply,
    pointedChartTraceForm_apply, dualPointOfDerivation_restrictPointDerivation] using hTrace

end QtSelection.Geometry.MonomialChart.Atlas
