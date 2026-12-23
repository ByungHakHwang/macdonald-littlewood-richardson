import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph

/-!
# Affine products in the cover of two plane Hilbert schemes
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (S : Type u) [CommRing S] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

private def chartPairIso (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) :
    Spec (CommRingCat.of (PairRing S D E)) ≅
      pullback (ferrersChartInclusion S hn D ≫ ferrersToBase S hn)
        (ferrersChartInclusion S hm E ≫ ferrersToBase S hm) := by
  have hD : ferrersChartInclusion S hn D ≫ ferrersToBase S hn =
      Spec.map (CommRingCat.ofHom (algebraMap S (CoordinateRing S (ferrersWords D)))) :=
    chartInGlued_comp_gluedToBase S ferrersWords (ferrersWords_hasOne hn) D
  have hE : ferrersChartInclusion S hm E ≫ ferrersToBase S hm =
      Spec.map (CommRingCat.ofHom (algebraMap S (CoordinateRing S (ferrersWords E)))) :=
    chartInGlued_comp_gluedToBase S ferrersWords (ferrersWords_hasOne hm) E
  exact (pullbackSpecIso S (CoordinateRing S (ferrersWords D))
    (CoordinateRing S (ferrersWords E))).symm ≪≫ pullback.congrHom hD.symm hE.symm

@[reassoc]
private theorem chartPairIso_hom_fst (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) :
    (chartPairIso S hn hm D E).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := S))) := by
  rw [chartPairIso, Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
    pullback.lift_fst, Category.comp_id]
  exact pullbackSpecIso_inv_fst _ _ _

@[reassoc]
private theorem chartPairIso_hom_snd (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) :
    (chartPairIso S hn hm D E).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := S)).toRingHom) := by
  rw [chartPairIso, Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
    pullback.lift_snd, Category.comp_id]
  exact pullbackSpecIso_inv_snd _ _ _

/-- The open cover of the relative product by spectra of tensor products of
the two universal coordinate rings. -/
def chartPairOpenCover : (pullback (ferrersToBase S hn) (ferrersToBase S hm)).OpenCover := by
  let C := Scheme.Pullback.openCoverOfLeftRight
    (glueData S ferrersWords (ferrersWords_hasOne hn)).openCover
    (glueData S ferrersWords (ferrersWords_hasOne hm)).openCover
    (ferrersToBase S hn) (ferrersToBase S hm)
  refine C.copy (FerrersIndex.{u} n × FerrersIndex.{u} m)
    (fun p ↦ Spec (CommRingCat.of (PairRing S p.1 p.2)))
    (fun p ↦ chartPairInclusion S p.1 p.2 hn hm) (Equiv.refl _)
    (fun p ↦ chartPairIso S hn hm p.1 p.2) ?_
  rintro ⟨D, E⟩
  change chartPairInclusion S D E hn hm = (chartPairIso S hn hm D E).hom ≫
    pullback.map _ _ _ _ (ferrersChartInclusion S hn D) (ferrersChartInclusion S hm E)
      (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  apply pullback.hom_ext
  · rw [chartPairInclusion_fst, Category.assoc, pullback.lift_fst, chartPairIso_hom_fst_assoc]
  · rw [chartPairInclusion_snd, Category.assoc, pullback.lift_snd, chartPairIso_hom_snd_assoc]

end QtSelection.Geometry.MonomialChart.Atlas
