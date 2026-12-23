import QtSelection.Geometry.Blowup.ReesProjection
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantGeneric

/-!
# The actual isospectral charts as standard opens of the alternating Rees Proj
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QtSelection.Algebra.Rees QtSelection.Geometry.Blowup

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n)

local notation "B" => OrderedCoordinateRing K n
local notation "I" => orderedAlternatingIdeal K n

/-- The Rees blowup of the ordinary alternating ideal in the ordered plane. -/
abbrev orderedAlternatingBlowup (n : ℕ) := Proj (grading (orderedAlternatingIdeal K n))

/-- The open cover of the actual reduced isospectral scheme by its ordered Ferrers charts. -/
def isospectralFerrersOpenCover : (isospectralHilbertScheme K hn).OpenCover :=
  Scheme.Cover.mkOfCovers (FerrersIndex.{u} n)
    (fun D ↦ Spec (CommRingCat.of (reducedOrderedChartRing K D)))
    (fun D ↦ isospectralChartInclusion K hn D) (by
      intro x
      let C := (glueData K ferrersWords (ferrersWords_hasOne hn)).openCover
      let p := isospectralToHilbert K hn
      obtain ⟨D, z, hz⟩ := C.exists_eq (p x)
      change FerrersIndex.{u} n at D
      let q := ferrersChartInclusion K hn D
      have hmem : x ∈ Set.range (pullback.fst p q) := by
        rw [IsOpenImmersion.range_pullbackFst]
        exact ⟨z, hz⟩
      obtain ⟨y, hy⟩ := hmem
      let h := isospectralChartInclusion_isPullback K hn D
      refine ⟨D, h.isoPullback.inv y, ?_⟩
      have he : h.isoPullback.inv ≫ isospectralChartInclusion K hn D = pullback.fst p q := by
        exact (congrArg (h.isoPullback.inv ≫ ·) h.isoPullback_hom_fst.symm).trans
          (Iso.inv_hom_id_assoc h.isoPullback _)
      change (h.isoPullback.inv ≫ isospectralChartInclusion K hn D) y = x
      rwa [he])

variable (D : FerrersIndex.{u} n)

local notation "δ" => orderedPolynomialAlternant K (ferrersWords D)
local notation "A" => reducedOrderedChartRing K D

omit [Algebra ℚ K] [IsAlgClosed K] in
theorem orderedPolynomialFerrersAlternant_mem_alternatingIdeal : δ ∈ I :=
  Ideal.subset_span (orderedPolynomialRelabel_alternant K (ferrersWords D))

private def actualToReesChartEquiv : A ≃+* chartAlgebra I δ :=
  reducedOrderedChartAlternatingBlowupEquiv K D hn

private theorem actualToReesChartEquiv_symm_algebraMap (p : B) :
    (actualToReesChartEquiv K hn D).symm (algebraMap B (chartAlgebra I δ) p) =
      reducedOrderedChartOrderedHom K D p := by
  apply (actualToReesChartEquiv K hn D).injective
  rw [RingEquiv.apply_symm_apply]
  exact (reducedOrderedChartAlternatingBlowupEquiv_ordered K D hn p).symm

/-- The actual reduced ordered Ferrers chart maps isomorphically onto the
degree-one standard open of the alternating Rees blowup. -/
def isospectralChartToAlternatingBlowup : Spec (CommRingCat.of A) ⟶ orderedAlternatingBlowup K n :=
  Spec.map (CommRingCat.ofHom (actualToReesChartEquiv K hn D).symm.toRingHom) ≫
    reesChartInclusion I δ (orderedPolynomialFerrersAlternant_mem_alternatingIdeal K D)
      (orderedPolynomialFerrersAlternant_ne_zero K D hn)

instance isospectralChartToAlternatingBlowup_isOpenImmersion :
    IsOpenImmersion (isospectralChartToAlternatingBlowup K hn D) := by
  let f : CommRingCat.of (chartAlgebra I δ) ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (actualToReesChartEquiv K hn D).symm.toRingHom
  let : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr (actualToReesChartEquiv K hn D).symm.bijective
  change IsOpenImmersion (Spec.map f ≫ reesChartInclusion I δ
    (orderedPolynomialFerrersAlternant_mem_alternatingIdeal K D)
    (orderedPolynomialFerrersAlternant_ne_zero K D hn))
  infer_instance

@[reassoc]
theorem isospectralChartToAlternatingBlowup_comp_projection :
    isospectralChartToAlternatingBlowup K hn D ≫ reesProjection I =
      isospectralChartInclusion K hn D ≫ isospectralToOrderedPoints K hn := by
  rw [isospectralChartToAlternatingBlowup, Category.assoc, reesChartInclusion_comp_projection,
    isospectralChartInclusion_toOrderedPoints, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : B →+* A ↦ Spec.map (CommRingCat.ofHom f))
  exact RingHom.ext (actualToReesChartEquiv_symm_algebraMap K hn D)

end QtSelection.Geometry.MonomialChart.Atlas
