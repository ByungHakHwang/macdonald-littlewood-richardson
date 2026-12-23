import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.AffineFamilies

/-!
# The affine triple Hilbert chart

The tensor product of three Ferrers coordinate rings gives an open chart
of the ambient product for the union graph.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Algebra.TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4

variable (S : Type u) [CommRing S] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "A" => PairRing S D E
local notation "B" => CoordinateRing S (ferrersWords F)

/-- The ring of the product chart of three Ferrers coordinate rings. -/
abbrev TripleChartRing : Type u := A ⊗[S] B

/-- The product of the three chart inclusions, on the spectrum of the
triple tensor product. -/
def chartTripleInclusion :
    Spec (CommRingCat.of (TripleChartRing S D E F)) ⟶ unionGraphAmbient S hn hm h :=
  (pullbackSpecIso S A B).inv ≫
    pullback.map (Spec.algebraMap S A) (Spec.algebraMap S B)
      (inputPairToBase S hn hm) (ferrersToBase S h)
      (chartPairInclusion S D E hn hm) (ferrersChartInclusion S h F) (𝟙 _)
      (by rw [Category.comp_id]; exact (chartPairInclusion_over_base S D E hn hm).symm)
      (by
        rw [Category.comp_id]
        exact (chartInGlued_comp_gluedToBase S ferrersWords (ferrersWords_hasOne h) F).symm)

instance : IsOpenImmersion (chartTripleInclusion S D E F hn hm h) := by
  let : IsOpenImmersion (chartPairInclusion S D E hn hm) :=
    inferInstanceAs (IsOpenImmersion ((chartPairOpenCover S hn hm).f (D, E)))
  unfold chartTripleInclusion
  infer_instance

@[reassoc] theorem chartTripleInclusion_fst :
    chartTripleInclusion S D E F hn hm h ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (includeLeft : A →ₐ[S] TripleChartRing S D E F).toRingHom) ≫
        chartPairInclusion S D E hn hm := by
  simp only [chartTripleInclusion, Category.assoc, pullback.lift_fst,
    pullbackSpecIso_inv_fst'_assoc]
  rfl

@[reassoc] theorem chartTripleInclusion_snd :
    chartTripleInclusion S D E F hn hm h ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (includeRight : B →ₐ[S] TripleChartRing S D E F).toRingHom) ≫
        ferrersChartInclusion S h F := by
  simp only [chartTripleInclusion, Category.assoc, pullback.lift_snd,
    pullbackSpecIso_inv_snd_assoc]
  rfl

variable {T : Type u} [CommRing T] [Algebra S T]

/-- The three components of a point in the affine triple chart are the three
families obtained by restricting the ring map to the tensor factors. -/
theorem specMap_chartTripleInclusion (p : TripleChartRing S D E F →ₐ[S] T) :
    Spec.map (CommRingCat.ofHom p.toRingHom) ≫ chartTripleInclusion S D E F hn hm h =
      familyTriplePoint (S := S) hn hm h
        (chartAffineFamily ((p.comp includeLeft).comp includeLeft) (by simp))
        (chartAffineFamily ((p.comp includeLeft).comp includeRight) (by simp))
        (chartAffineFamily (p.comp includeRight) (by simp)) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, chartTripleInclusion_fst, familyTriplePoint_fst]
    apply pullback.hom_ext
    · simp only [Category.assoc, chartPairInclusion_fst, familyInputPair_fst,
        chartAffineFamily_toFerrers]
      rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      rfl
    · simp only [Category.assoc, chartPairInclusion_snd, familyInputPair_snd,
        chartAffineFamily_toFerrers]
      rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      rfl
  · simp only [Category.assoc, chartTripleInclusion_snd, familyTriplePoint_snd,
      chartAffineFamily_toFerrers]
    rw [← Category.assoc, ← Spec.map_comp]
    rfl

end QtSelection.Geometry.MonomialChart.Atlas
