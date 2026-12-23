import QtSelection.Geometry.Cohomology.SchemeOrderedCechTotal
import QtSelection.Geometry.Cohomology.AffineLinearSectionsExact
import QtSelection.Geometry.Cohomology.SingleRowTotal
import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-!
# Horizontal comparison for ordered Čech totals

The Čech degree functors are exact on short exact sequences of quasi-coherent modules when the
intersections are affine. The total complex of a one-term sheaf complex is its Čech complex,
shifted by the degree of the sheaf.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex HomologicalComplex₂
open Stacks.CategoryTheory.CechComplex
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)

local notation "c" => ComplexShape.up ℤ
local notation "c₀" => ComplexShape.up ℕ
local notation "e" => ComplexShape.embeddingUpIntGE 0

/-- The Čech complex of a short exact sequence of modules is short exact when all intersections
are affine and the second and third sheaves are quasi-coherent. -/
theorem orderedSchemeCech_shortExact_of_affine
    (hInter : ∀ p (x : IncreasingCech.Index ι p), IsAffineOpen (inter U x.val))
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    (S.map (orderedSchemeCechFunctor f U)).ShortExact := by
  let T := S.map (schemeModuleSectionFunctor f)
  change (T.map (IncreasingCech.complexFunctor U)).ShortExact
  apply IncreasingCech.shortExact_map_complexFunctor
  intro p x
  exact schemeLinearSections_shortExact_of_affine f _ (hInter p x) S hS

/-- Evaluation in a nonnegative degree after extending the ordered Čech complex to `ℤ`. -/
def orderedSchemeCechIntEvalIso (n : ℕ) :
    orderedSchemeCechIntFunctor f U ⋙ HomologicalComplex.eval _ c (n : ℤ) ≅
      orderedSchemeCechFunctor f U ⋙ HomologicalComplex.eval _ c₀ n :=
  NatIso.ofComponents (fun M ↦ ((orderedSchemeCechFunctor f U).obj M).extendXIso (e)
    (show (e).f n = (n : ℤ) by simp [ComplexShape.embeddingUpIntGE])) fun {M N} g ↦ by
      change (extendMap ((orderedSchemeCechFunctor f U).map g) (e)).f (n : ℤ) ≫ _ = _
      let KM := (orderedSchemeCechFunctor f U).obj M
      let KN := (orderedSchemeCechFunctor f U).obj N
      let h : (e).f n = (n : ℤ) := by simp [ComplexShape.embeddingUpIntGE]
      let ψ : KM ⟶ KN := (orderedSchemeCechFunctor f U).map g
      let eM := KM.extendXIso (e) h
      let eN := KN.extendXIso (e) h
      change (extendMap ψ (e)).f (n : ℤ) ≫ eN.hom = eM.hom ≫ ψ.f n
      have hmap := congrArg (fun m => m ≫ eN.hom) (extendMap_f ψ (e) h)
      exact hmap.trans (by rw [Category.assoc, Category.assoc, eN.inv_hom_id, Category.comp_id])

/-- The integer-indexed ordered Čech complex vanishes in negative degrees. -/
theorem orderedSchemeCechInt_isZero_neg (M : X.Modules) (q : ℤ) (hq : q < 0) :
    IsZero (((orderedSchemeCechIntFunctor f U).obj M).X q) := by
  change IsZero ((((orderedSchemeCechFunctor f U).obj M).extend (e)).X q)
  apply HomologicalComplex.isZero_extend_X
  intro n hn
  have h : (n : ℤ) = q := by simpa [ComplexShape.embeddingUpIntGE] using hn
  omega

/-- A finite cover gives Čech complexes supported in the interval from zero to the number of
cover members minus one. -/
theorem orderedSchemeCechInt_isZero_outside [Fintype ι] (M : X.Modules) (q : ℤ)
    (hq : q ∉ Finset.Icc (0 : ℤ) ((Fintype.card ι : ℤ) - 1)) :
    IsZero (((orderedSchemeCechIntFunctor f U).obj M).X q) := by
  by_cases hneg : q < 0
  · exact orderedSchemeCechInt_isZero_neg f U M q hneg
  · have hcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (not_lt.mp hneg)
    rw [Finset.mem_Icc] at hq
    have hCard : Fintype.card ι ≤ q.toNat := by omega
    have h := (orderedSchemeCechIntEvalIso f U q.toNat).app M
    have hz := (orderedSchemeCechFunctor_isZero_X f U M q.toNat hCard).of_iso h
    simpa only [Functor.comp_obj, HomologicalComplex.eval_obj, hcast] using hz

/-- Every integer Čech degree of a short exact sequence stays short exact under the affine
intersection hypotheses. -/
theorem orderedSchemeCechIntEval_shortExact_of_affine
    (hInter : ∀ p (x : IncreasingCech.Index ι p), IsAffineOpen (inter U x.val))
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] (q : ℤ) :
    (S.map (orderedSchemeCechIntFunctor f U ⋙ HomologicalComplex.eval _ c q)).ShortExact := by
  by_cases hneg : q < 0
  · let T := S.map (orderedSchemeCechIntFunctor f U ⋙ HomologicalComplex.eval _ c q)
    have hz (M : X.Modules) := orderedSchemeCechInt_isZero_neg f U M q hneg
    exact ShortComplex.ShortExact.mk' (T.exact_of_isZero_X₂ (hz S.X₂))
      ((hz S.X₁).mono T.f) ((hz S.X₃).epi T.g)
  · have h : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (not_lt.mp hneg)
    let n := q.toNat
    have hS' := (orderedSchemeCech_shortExact_of_affine f U hInter S hS).map_of_exact
      (HomologicalComplex.eval _ c₀ n)
    have hS'' := ShortComplex.shortExact_of_iso (S.mapNatIso (orderedSchemeCechIntEvalIso f U n).symm) hS'
    simpa only [n, h] using hS''

end QtSelection.Geometry.Cohomology
