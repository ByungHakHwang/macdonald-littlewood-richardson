import QtSelection.Geometry.Canonical.CochainLinearDualExtNaturality
import QtSelection.Geometry.Canonical.ExtOfPairedCechTotals
import QtSelection.Geometry.Cohomology.SchemeOrderedCechTotalNaturality

/-!
# Naturality of Ext calculated by paired Čech totals
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CochainComplex HomologicalComplex HomologicalComplex₂
open CategoryTheory.Abelian CategoryTheory.Limits

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)

local notation "B" => orderedSchemeCechBicomplex f U
local notation "bmap" => orderedSchemeCechBicomplexMap f U
local notation "tmap" => orderedSchemeCechTotalMap f U

/-- Čech total cohomology calculated by a single vertical row is natural in the sheaf complex. -/
@[reassoc]
theorem orderedSchemeCechTotalColumnCohomologyIso_naturality
    {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L) (a b a' b' q n : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] [L.IsStrictlyGE a'] [L.IsStrictlyLE b']
    (hK : ∀ p r, r ≠ q → IsZero (((B K).X p).homology r))
    (hL : ∀ p r, r ≠ q → IsZero (((B L).X p).homology r)) :
    homologyMap (tmap φ) n ≫ (orderedSchemeCechTotalColumnCohomologyIso f U L a' b' q n hL).hom =
      (orderedSchemeCechTotalColumnCohomologyIso f U K a b q n hK).hom ≫
        homologyMap (bicomplexColumnCohomologyMap (bmap φ) q) (n - q) := by
  exact boundedBicomplexTotalSingleCohomologyRowIso_naturality
    (bmap φ) a b a' b' q n _ _ hK hL

theorem orderedSchemeCechTotalColumnCohomologyIsoAt_naturality
    {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L) (a b a' b' q n r : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] [L.IsStrictlyGE a'] [L.IsStrictlyLE b']
    (hK : ∀ p i, i ≠ q → IsZero (((B K).X p).homology i))
    (hL : ∀ p i, i ≠ q → IsZero (((B L).X p).homology i)) (hn : n - q = r) :
    homologyMap (tmap φ) n ≫ (orderedSchemeCechTotalColumnCohomologyIsoAt f U L a' b' q n r hL hn).hom =
      (orderedSchemeCechTotalColumnCohomologyIsoAt f U K a b q n r hK hn).hom ≫
        homologyMap (bicomplexColumnCohomologyMap (bmap φ) q) r := by
  subst r
  exact orderedSchemeCechTotalColumnCohomologyIso_naturality f U φ a b a' b' q n hK hL

end QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical

open QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)

local notation "B" => orderedSchemeCechBicomplex f U
local notation "T" => orderedSchemeCechTotal f U
local notation "bmap" => orderedSchemeCechBicomplexMap f U
local notation "tmap" => orderedSchemeCechTotalMap f U
local notation "Q" => fun K q => bicomplexColumnCohomology (B K) q
local notation "qmap" => fun φ q => bicomplexColumnCohomologyMap (bmap φ) q

/-- Compatible maps of the paired sheaf complexes give the precomposition action on
actual Ext through the second Čech total. -/
theorem extLinearEquivOfPairedCechTotals_precomp
    (K K' L L' : CochainComplex X.Modules ℤ) (a b a' b' c d c' d' q : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] [K'.IsStrictlyGE a'] [K'.IsStrictlyLE b']
    [L.IsStrictlyGE c] [L.IsStrictlyLE d] [L'.IsStrictlyGE c'] [L'.IsStrictlyLE d']
    (hK : ∀ p r, r ≠ q → IsZero (((B K).X p).homology r))
    (hK' : ∀ p r, r ≠ q → IsZero (((B K').X p).homology r))
    (hL : ∀ p r, r ≠ 0 → IsZero (((B L).X p).homology r))
    (hL' : ∀ p r, r ≠ 0 → IsZero (((B L').X p).homology r))
    (hProj : ∀ p, Projective ((Q K q).X p)) (hProj' : ∀ p, Projective ((Q K' q).X p))
    (e : Q L 0 ≅ cochainLinearDual (Q K q)) (e' : Q L' 0 ≅ cochainLinearDual (Q K' q))
    (A A' : ModuleCat.{u} R) (hA : (T K).homology 0 ≅ A) (hA' : (T K').homology 0 ≅ A')
    (h0 : ∀ i : ℤ, i ≠ 0 → IsZero ((T K).homology i))
    (h0' : ∀ i : ℤ, i ≠ 0 → IsZero ((T K').homology i))
    (φ : K ⟶ K') (ψ : L' ⟶ L) (g : A ⟶ A')
    (hg : homologyMap (tmap φ) 0 ≫ hA'.hom = hA.hom ≫ g)
    (he : (qmap ψ 0) ≫ e.hom = e'.hom ≫ cochainLinearDualMap (qmap φ q))
    (n : ℕ) (x : Ext A' (ModuleCat.of R R) n) :
    extLinearEquivOfPairedCechTotals f U K L a b c d q hK hL hProj e A hA h0 n
        ((Ext.mk₀ g).comp x (zero_add n)) =
      homologyMap (tmap ψ) ((n : ℤ) + q)
        (extLinearEquivOfPairedCechTotals f U K' L' a' b' c' d' q hK' hL' hProj' e' A' hA' h0' n x) := by
  let eK := orderedSchemeCechTotalColumnCohomologyIsoAt f U K a b q 0 (-q) hK (zero_sub q)
  let eK' := orderedSchemeCechTotalColumnCohomologyIsoAt f U K' a' b' q 0 (-q) hK' (zero_sub q)
  have hKe : homologyMap (tmap φ) 0 ≫ eK'.hom = eK.hom ≫ homologyMap (qmap φ q) (-q) :=
    orderedSchemeCechTotalColumnCohomologyIsoAt_naturality f U φ a b a' b' q 0 (-q) hK hK' (zero_sub q)
  have hg' : homologyMap (qmap φ q) (-q) ≫ (eK'.symm ≪≫ hA').hom =
      (eK.symm ≪≫ hA).hom ≫ g := by
    have hInv : homologyMap (qmap φ q) (-q) ≫ eK'.inv = eK.inv ≫ homologyMap (tmap φ) 0 := by
      apply (cancel_mono eK'.hom).mp
      rw [Category.assoc, eK'.inv_hom_id, Category.comp_id, Category.assoc, hKe, eK.inv_hom_id_assoc]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% hInv, hg]
  have hh : (n : ℤ) + q - 0 = (n : ℤ) - -q := by omega
  let eL := orderedSchemeCechTotalColumnCohomologyIsoAt f U L c d 0 ((n : ℤ) + q)
    ((n : ℤ) - -q) hL hh
  let eL' := orderedSchemeCechTotalColumnCohomologyIsoAt f U L' c' d' 0 ((n : ℤ) + q)
    ((n : ℤ) - -q) hL' hh
  have hLe : homologyMap (tmap ψ) ((n : ℤ) + q) ≫ eL.hom =
      eL'.hom ≫ homologyMap (qmap ψ 0) ((n : ℤ) - -q) :=
    orderedSchemeCechTotalColumnCohomologyIsoAt_naturality f U ψ c' d' c d 0
      ((n : ℤ) + q) ((n : ℤ) - -q) hL' hL hh
  have hLinv : homologyMap (qmap ψ 0) ((n : ℤ) - -q) ≫ eL.inv =
      eL'.inv ≫ homologyMap (tmap ψ) ((n : ℤ) + q) := by
    apply (cancel_mono eL.hom).mp
    rw [Category.assoc, eL.inv_hom_id, Category.comp_id, Category.assoc, hLe, eL'.inv_hom_id_assoc]
  have hcon (M : CochainComplex X.Modules ℤ) (a b : ℤ) [M.IsStrictlyGE a] [M.IsStrictlyLE b]
      (hM : ∀ p r, r ≠ q → IsZero (((B M).X p).homology r))
      (hM0 : ∀ j : ℤ, j ≠ 0 → IsZero ((T M).homology j)) (i : ℤ) (hi : i ≠ -q) :
      IsZero ((Q M q).homology i) := by
    let eM : (T M).homology (i + q) ≅ (Q M q).homology i := by
      simpa only [add_sub_cancel_right] using orderedSchemeCechTotalColumnCohomologyIso f U M a b q
        (i + q) hM
    exact (hM0 (i + q) (by omega)).of_iso eM.symm
  let : (Q K q).IsStrictlyLE b := orderedSchemeCechColumnCohomology_isStrictlyLE f U K b q
  let : (Q K' q).IsStrictlyLE b' := orderedSchemeCechColumnCohomology_isStrictlyLE f U K' b' q
  let : ∀ p, Projective ((Q K q).X p) := hProj
  let : ∀ p, Projective ((Q K' q).X p) := hProj'
  let : (Q K q).IsGE (-q) := (isGE_iff (Q K q) (-q)).mpr fun i _ =>
    (exactAt_iff_isZero_homology _ _).mpr (hcon K a b hK h0 i (by omega))
  let : (Q K q).IsLE (-q) := (isLE_iff (Q K q) (-q)).mpr fun i _ =>
    (exactAt_iff_isZero_homology _ _).mpr (hcon K a b hK h0 i (by omega))
  let : (Q K' q).IsGE (-q) := (isGE_iff (Q K' q) (-q)).mpr fun i _ =>
    (exactAt_iff_isZero_homology _ _).mpr (hcon K' a' b' hK' h0' i (by omega))
  let : (Q K' q).IsLE (-q) := (isLE_iff (Q K' q) (-q)).mpr fun i _ =>
    (exactAt_iff_isZero_homology _ _).mpr (hcon K' a' b' hK' h0' i (by omega))
  let z := extLinearEquivOfBoundedPairedShift (Q K' q) (Q L' 0) b' (-q) A' n (eK'.symm ≪≫ hA') e' x
  have hExt := extLinearEquivOfBoundedPairedShift_precomp (Q K q) (Q K' q) (Q L 0) (Q L' 0)
    b b' (-q) A A' n (eK.symm ≪≫ hA) (eK'.symm ≪≫ hA') e e' (qmap φ q) (qmap ψ 0) g hg' he x
  change eL.inv (extLinearEquivOfBoundedPairedShift (Q K q) (Q L 0) b (-q) A n (eK.symm ≪≫ hA) e
        ((Ext.mk₀ g).comp x (zero_add n))) = (eL'.inv ≫ homologyMap (tmap ψ) ((n : ℤ) + q)) z
  rw [hExt]
  exact congrArg (fun v => v z) hLinv

end QtSelection.Geometry.Canonical
