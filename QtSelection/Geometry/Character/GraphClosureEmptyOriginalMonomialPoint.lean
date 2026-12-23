import QtSelection.Geometry.Character.GraphClosureEmptyOriginalAmbientPointEval
import QtSelection.Geometry.Replication.EmptyInputGeometry

/-!
# The original one-input rational points are the monomial triples
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Algebra.TensorProduct

namespace QtSelection.Geometry.Character

open Replication MonomialChart.Atlas MonomialChart.Representable QuadraticChart

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private theorem familyToFerrers_diagonal_comparison {n : ℕ} (hn : 0 < n)
    (F : AffineFamily PlaneVar ℂ n) :
    familyToFerrers hn F ≫ emptyInputGraphDiagonal ℂ hn ≫ (emptyInputHilbertAmbientComparison ℂ hn).hom =
      familyToHilbert ℂ F ≫ emptyInputUnionGraph ℂ n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n =>
    let t := hilbertToBase ℂ (n + 1)
    have hfst : (emptyInputHilbertAmbientComparison ℂ hn).hom ≫ pullback.fst t t = pullback.fst t t := by
      unfold emptyInputHilbertAmbientComparison
      rw [asIso_hom, pullback.map, pullback.lift_fst]
      exact Category.comp_id _
    have hsnd : (emptyInputHilbertAmbientComparison ℂ hn).hom ≫ pullback.snd t t = pullback.snd t t := by
      unfold emptyInputHilbertAmbientComparison
      rw [asIso_hom, pullback.map, pullback.lift_snd]
      exact Category.comp_id _
    have hF : familyToFerrers hn F = familyToHilbert ℂ F := rfl
    dsimp only [t] at hfst hsnd
    apply pullback.hom_ext
    · simp only [Category.assoc, hfst, pullback.diagonal_fst, Category.comp_id, hF]
    · simp only [Category.assoc, hsnd, pullback.diagonal_snd, Category.comp_id, hF]

private theorem familyToHilbert_cast_symm {m n : ℕ} (h : m = n) (F : AffineFamily PlaneVar ℂ n) :
    familyToHilbert ℂ (h.symm ▸ F) ≫ eqToHom (congrArg (hilbertScheme ℂ) h) = familyToHilbert ℂ F := by
  subst m
  simp

private theorem leftFamilyTriple_comparison {n : ℕ}
    (Z : AffineFamily PlaneVar ℂ 0) (F : AffineFamily PlaneVar ℂ n) :
    hilbertFamilyTriple ℂ Z F ((Nat.zero_add n).symm ▸ F) ≫ (emptyLeftHilbertAmbientIso ℂ n).hom =
      familyToHilbert ℂ F ≫ emptyInputUnionGraph ℂ n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, emptyLeftHilbertAmbientIso_hom_fst, hilbertFamilyTriple_fst_assoc,
      emptyLeftInputIso, asIso_hom, pullback.diagonal_fst, Category.comp_id]
    exact hilbertFamilyPair_snd ℂ Z F
  · simpa only [Category.assoc, emptyLeftHilbertAmbientIso_hom_snd, hilbertFamilyTriple_snd_assoc,
      pullback.diagonal_snd, Category.comp_id] using familyToHilbert_cast_symm (Nat.zero_add n) F

private theorem rightFamilyTriple_comparison {n : ℕ}
    (F : AffineFamily PlaneVar ℂ n) (Z : AffineFamily PlaneVar ℂ 0) :
    hilbertFamilyTriple ℂ F Z F ≫ (emptyRightHilbertAmbientIso ℂ n).hom =
      familyToHilbert ℂ F ≫ emptyInputUnionGraph ℂ n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, emptyRightHilbertAmbientIso_hom_fst, hilbertFamilyTriple_fst_assoc,
      emptyRightInputIso, asIso_hom, pullback.diagonal_fst, Category.comp_id]
    exact hilbertFamilyPair_fst ℂ F Z
  · simp only [Category.assoc, emptyRightHilbertAmbientIso_hom_snd, hilbertFamilyTriple_snd,
      pullback.diagonal_snd, Category.comp_id]

variable (D : YoungDiagram) (hn : 0 < D.card)

local notation "D₀" => diagramFerrersIndex.{0} D
local notation "C" => CoordinateRing ℂ (ferrersWords D₀)
local notation "R" => PairRing ℂ D₀ D₀
local instance : CommRing R :=
  @Algebra.TensorProduct.instCommRing ℂ C C inferInstance inferInstance inferInstance inferInstance inferInstance
local notation "v" => (monomialChartPoint.{0} (K := ℂ) ℂ D : C →ₐ[ℂ] ℂ)
local notation "i" => ferrersChartInclusion ℂ hn (D₀)
local notation "c" => chartPairInclusion ℂ (D₀) (D₀) hn hn
local notation "F" => namedDiagramAffineFamily ℂ D
local notation "Z" => namedDiagramAffineFamily ℂ (⊥ : YoungDiagram)
local notation "j" => emptyInputHilbertAmbientComparison ℂ hn

private theorem originalSameFerrersPairRationalPoint_normalized {X : Scheme} (eX : X ≅ emptyInputGraphAmbient ℂ hn) :
    emptyInputOriginalSameFerrersPairRationalPoint ℂ (D₀) hn eX (v) ≫ eX.hom =
      familyToFerrers hn (F) ≫ emptyInputGraphDiagonal ℂ hn := by
  let μ : R →ₐ[ℂ] C := lmul' ℂ
  let f := Spec.map (CommRingCat.ofHom (v).toRingHom)
  let q := emptyInputSameFerrersDiagonalChart ℂ (D₀)
  have hq : Spec.map (CommRingCat.ofHom ((v).comp μ).toRingHom) = f ≫ q := by
    change Spec.map (CommRingCat.ofHom ((v).comp μ).toRingHom) =
      Spec.map (CommRingCat.ofHom (v).toRingHom) ≫
        Spec.map (CommRingCat.ofHom («R» := R) (S := C) μ.toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hF : familyToFerrers hn (F) = f ≫ (i) :=
    familyToFerrers_of_basis hn (F) (D₀) (namedDiagramAffineFamily_hasMonomialBasis D)
  simp only [emptyInputOriginalSameFerrersPairRationalPoint, emptyInputOriginalSameFerrersPairChart,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, emptyInputHilbertSameFerrersPairChart_eq]
  change Spec.map (CommRingCat.ofHom ((v).comp μ).toRingHom) ≫ (c) = _
  rw [hq, Category.assoc, show q ≫ (c) = (i) ≫ emptyInputGraphDiagonal ℂ hn from
    emptyInputSameFerrersDiagonalChart_comm ℂ (D₀) hn]
  simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ emptyInputGraphDiagonal ℂ hn) hF.symm

/-- The left-empty field-valued point in the ordered sign calculation is the
literal monomial triple used in the geometry statement. -/
theorem emptyLeftOriginalSameFerrersPairRationalPoint_eq_hilbertDiagramTriplePoint :
    emptyInputOriginalSameFerrersPairRationalPoint ℂ (D₀) hn (emptyLeftNativeGraphAmbientIso ℂ hn) (v) =
      hilbertDiagramTriplePoint ⟨⊥, D, D⟩ (by simp) := by
  let e := emptyLeftNativeGraphAmbientIso ℂ hn
  apply (cancel_mono (e.hom ≫ (j).hom)).mp
  rw [← Category.assoc _ e.hom, originalSameFerrersPairRationalPoint_normalized,
    Category.assoc, familyToFerrers_diagonal_comparison]
  have he : e.hom ≫ (j).hom = (emptyLeftHilbertAmbientIso ℂ D.card).hom := by
    simp only [e, emptyLeftNativeGraphAmbientIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [he]
  exact (leftFamilyTriple_comparison (Z) (F)).symm

/-- The right-empty field-valued point in the ordered sign calculation is
the literal monomial triple with its empty factor in the original position. -/
theorem emptyRightOriginalSameFerrersPairRationalPoint_eq_hilbertDiagramTriplePoint :
    emptyInputOriginalSameFerrersPairRationalPoint ℂ (D₀) hn (emptyRightNativeGraphAmbientIso ℂ hn) (v) =
      hilbertDiagramTriplePoint ⟨D, ⊥, D⟩ (by simp) := by
  let e := emptyRightNativeGraphAmbientIso ℂ hn
  apply (cancel_mono (e.hom ≫ (j).hom)).mp
  rw [← Category.assoc _ e.hom, originalSameFerrersPairRationalPoint_normalized,
    Category.assoc, familyToFerrers_diagonal_comparison]
  have he : e.hom ≫ (j).hom = (emptyRightHilbertAmbientIso ℂ D.card).hom := by
    simp only [e, emptyRightNativeGraphAmbientIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [he]
  exact (rightFamilyTriple_comparison (F) (Z)).symm

end QtSelection.Geometry.Character
