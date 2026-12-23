import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.TripleChartOpen

/-!
# The affine Ferrers cover of the union graph ambient scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Algebra.TensorProduct

universe u

set_option maxSynthPendingDepth 4

variable (S : Type u) [CommRing S] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

section Chart

variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))

local notation "A" => PairRing S D E
local notation "B" => CoordinateRing S (ferrersWords F)

private def chartTripleIso : Spec (CommRingCat.of (TripleChartRing S D E F)) ≅
    pullback (chartPairInclusion S D E hn hm ≫ inputPairToBase S hn hm)
      (ferrersChartInclusion S h F ≫ ferrersToBase S h) := by
  have hPair : chartPairInclusion S D E hn hm ≫ inputPairToBase S hn hm =
      Spec.map (CommRingCat.ofHom (algebraMap S A)) := chartPairInclusion_over_base S D E hn hm
  have hOutput : ferrersChartInclusion S h F ≫ ferrersToBase S h =
      Spec.map (CommRingCat.ofHom (algebraMap S B)) :=
    chartInGlued_comp_gluedToBase S ferrersWords (ferrersWords_hasOne h) F
  exact (pullbackSpecIso S A B).symm ≪≫ pullback.congrHom hPair.symm hOutput.symm

@[reassoc]
private theorem chartTripleIso_hom_fst : (chartTripleIso S hn hm h D E F).hom ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (includeLeft : A →ₐ[S] TripleChartRing S D E F).toRingHom) := by
  rw [chartTripleIso, Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
    pullback.lift_fst, Category.comp_id]
  exact pullbackSpecIso_inv_fst S A B

@[reassoc]
private theorem chartTripleIso_hom_snd : (chartTripleIso S hn hm h D E F).hom ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (includeRight : B →ₐ[S] TripleChartRing S D E F).toRingHom) := by
  rw [chartTripleIso, Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
    pullback.lift_snd, Category.comp_id]
  exact pullbackSpecIso_inv_snd S A B

end Chart

/-- The ambient product is covered by the spectra of the triple Ferrers coordinate rings. -/
def chartTripleOpenCover : (unionGraphAmbient S hn hm h).OpenCover := by
  let C := Scheme.Pullback.openCoverOfLeftRight
    (chartPairOpenCover S hn hm) (glueData S ferrersWords (ferrersWords_hasOne h)).openCover
    (inputPairToBase S hn hm) (ferrersToBase S h)
  refine C.copy ((FerrersIndex.{u} n × FerrersIndex.{u} m) × FerrersIndex.{u} (n + m))
    (fun i ↦ Spec (CommRingCat.of (TripleChartRing S i.1.1 i.1.2 i.2)))
    (fun i ↦ chartTripleInclusion S i.1.1 i.1.2 i.2 hn hm h) (Equiv.refl _)
    (fun i ↦ chartTripleIso S hn hm h i.1.1 i.1.2 i.2) ?_
  rintro ⟨⟨D, E⟩, F⟩
  change chartTripleInclusion S D E F hn hm h = (chartTripleIso S hn hm h D E F).hom ≫
    pullback.map _ _ _ _ (chartPairInclusion S D E hn hm) (ferrersChartInclusion S h F)
      (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  apply pullback.hom_ext
  · rw [chartTripleInclusion_fst, Category.assoc, pullback.lift_fst, chartTripleIso_hom_fst_assoc]
  · rw [chartTripleInclusion_snd, Category.assoc, pullback.lift_snd, chartTripleIso_hom_snd_assoc]

/-- Every point of the actual ambient scheme belongs to the range of one triple chart. -/
theorem exists_mem_chartTripleOpensRange (x : unionGraphAmbient S hn hm h) :
    ∃ i : (FerrersIndex.{u} n × FerrersIndex.{u} m) × FerrersIndex.{u} (n + m),
      x ∈ (chartTripleInclusion S i.1.1 i.1.2 i.2 hn hm h).opensRange := by
  obtain ⟨i, y, hy⟩ := (chartTripleOpenCover S hn hm h).exists_eq x
  exact ⟨i, Scheme.Hom.mem_opensRange.mpr ⟨y, hy⟩⟩

end QtSelection.Geometry.Character
