import QtSelection.Geometry.Canonical.CochainLinearDualShift
import QtSelection.Geometry.Cohomology.BicomplexRowTruncation
import QtSelection.Geometry.Cohomology.SchemeOrderedCechTotal

/-!
# Ext from two paired Čech total complexes

A bounded sheaf complex with a single projective Čech cohomology row
computes Ext of its total degree-zero cohomology. When a second complex
has the transposed row in Čech degree zero, its total cohomology gives
these Ext groups in the corresponding shifted degrees.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CochainComplex HomologicalComplex
open CategoryTheory.Abelian CategoryTheory.Limits

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)

local notation "B" => orderedSchemeCechBicomplex f U
local notation "T" => orderedSchemeCechTotal f U
local notation "Q" => fun K q => bicomplexColumnCohomology (B K) q

/-- For a bounded sheaf complex whose vertical Čech cohomology is concentrated in degree
`q`, the total cohomology is calculated by that row shifted by `q`. -/
def orderedSchemeCechTotalColumnCohomologyIso
    (K : CochainComplex X.Modules ℤ) (a b q n : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hK : ∀ p r, r ≠ q → IsZero (((B K).X p).homology r)) :
    ((T K).homology n) ≅ (Q K q).homology (n - q) := by
  apply boundedBicomplexTotalSingleCohomologyRowIso (B K) a b q n _ hK
  intro p hp r
  apply orderedSchemeCechBicomplex_isZero_of_isZero
  rw [Finset.mem_Icc, not_and_or] at hp
  rcases hp with hp | hp
  · exact K.isZero_of_isStrictlyGE a p (lt_of_not_ge hp)
  · exact K.isZero_of_isStrictlyLE b p (lt_of_not_ge hp)

def orderedSchemeCechTotalColumnCohomologyIsoAt
    (K : CochainComplex X.Modules ℤ) (a b q n r : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hK : ∀ p i, i ≠ q → IsZero (((B K).X p).homology i)) (hn : n - q = r) :
    ((T K).homology n) ≅ (Q K q).homology r := by
  subst r
  exact orderedSchemeCechTotalColumnCohomologyIso f U K a b q n hK

theorem orderedSchemeCechColumnCohomology_isStrictlyLE
    (K : CochainComplex X.Modules ℤ) (b q : ℤ) [K.IsStrictlyLE b] :
    (Q K q).IsStrictlyLE b := by
  rw [isStrictlyLE_iff]
  intro p hp
  have h : IsZero (K.X p) := K.isZero_of_isStrictlyLE b p hp
  exact ((orderedSchemeCechIntFunctor f U) ⋙ homologyFunctor _ (.up ℤ) q).map_isZero h

end QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical

open QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)

local notation "B" => orderedSchemeCechBicomplex f U
local notation "T" => orderedSchemeCechTotal f U
local notation "Q" => fun K q => bicomplexColumnCohomology (B K) q

/-- Paired projective Čech rows give Ext by the actual second total cohomology. -/
def extLinearEquivOfPairedCechTotals
    (K L : CochainComplex X.Modules ℤ) (a b a' b' q : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] [L.IsStrictlyGE a'] [L.IsStrictlyLE b']
    (hK : ∀ p r, r ≠ q → IsZero (((B K).X p).homology r))
    (hL : ∀ p r, r ≠ 0 → IsZero (((B L).X p).homology r))
    (hProj : ∀ p, Projective ((Q K q).X p))
    (e : Q L 0 ≅ cochainLinearDual (Q K q))
    (A : ModuleCat.{u} R) (hA : (T K).homology 0 ≅ A)
    (h0 : ∀ i : ℤ, i ≠ 0 → IsZero ((T K).homology i)) (n : ℕ) :
    Ext A (ModuleCat.of R R) n ≃ₗ[R] (T L).homology ((n : ℤ) + q) := by
  let QK := Q K q
  let QL := Q L 0
  let eK (i : ℤ) : (T K).homology (i + q) ≅ QK.homology i := by
    simpa only [add_sub_cancel_right] using
      orderedSchemeCechTotalColumnCohomologyIso f U K a b q (i + q) hK
  have hQ (i : ℤ) (hi : i ≠ -q) : IsZero (QK.homology i) :=
    (h0 (i + q) (by omega)).of_iso (eK i).symm
  let _ : QK.IsStrictlyLE b := orderedSchemeCechColumnCohomology_isStrictlyLE f U K b q
  let _ : ∀ p, Projective (QK.X p) := hProj
  let _ : QK.IsGE (-q) := (isGE_iff QK (-q)).mpr fun i hi =>
    (exactAt_iff_isZero_homology _ _).mpr (hQ i (by omega))
  let _ : QK.IsLE (-q) := (isLE_iff QK (-q)).mpr fun i hi =>
    (exactAt_iff_isZero_homology _ _).mpr (hQ i (by omega))
  let e0 := orderedSchemeCechTotalColumnCohomologyIsoAt f U K a b q 0 (-q) hK (zero_sub q)
  let eeK : QK.homology (-q) ≅ A := e0.symm ≪≫ hA
  let eeL := orderedSchemeCechTotalColumnCohomologyIsoAt f U L a' b' 0 ((n : ℤ) + q)
    ((n : ℤ) - -q) hL (by omega)
  exact (extLinearEquivOfBoundedPairedShift QK QL b (-q) A n eeK e).trans eeL.symm.toLinearEquiv

end QtSelection.Geometry.Canonical
