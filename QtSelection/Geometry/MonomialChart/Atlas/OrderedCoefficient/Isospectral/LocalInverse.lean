import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.ChartBlocks
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SeparatedForward

/-!
# Affine inverse to the disjoint union map on a pencil open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart Representable CycleForm

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S]
variable {R : Type u} [CommRing R] [IsReduced R] [Algebra S R] {n m : ℕ}

/-- A framed affine piece of the separated isospectral output lifts through
the isospectral union when its pencil differences are units. -/
theorem exists_chartInverse_isospectralPairUnion (hn : 0 < n) (hm : 0 < m)
    (h : 0 < n + m) (a : Spec (CommRingCat.of R) ⟶ isospectralHilbertScheme S h)
    (D : FerrersIndex.{u} (n + m)) (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
    (p : OrderedLabel.{u} n → R × R) (q : OrderedLabel.{u} m → R × R) (s : R)
    (hH : a ≫ isospectralToHilbert S h =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S h D)
    (hP : a ≫ isospectralToOrderedPoints S h = orderedPointOf S (orderedAppend p q))
    (hsep : ∀ i j, IsUnit (pencilValue s (p i) - pencilValue s (q j))) :
    ∃ b : Spec (CommRingCat.of R) ⟶ (isospectralPairDisjointOpen S hn hm : Scheme),
      isospectralPairUnion S hn hm b h = a := by
  have hCompat : (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S h D) ≫
      ferrersCycleMap S h = orderedPointOf S (orderedAppend p q) ≫ orderedCycleMap S (n + m) := by
    rw [← hH, ← hP]
    simpa only [Category.assoc] using
      congrArg (a ≫ ·) (isospectralToHilbert_comp_ferrersCycleMap S h)
  have hForm := (chartOrderedPoint_compatible_iff S h D f (orderedAppend p q)).mp hCompat
  obtain ⟨G, H, _, _, hC, hInf, ⟨x, hxH, hxP⟩, ⟨y, hyH, hyP⟩⟩ :=
    exists_chartIsospectralBlocks_of_pencil S hn hm D f p q s hsep hForm
  have hxBase : x ≫ isospectralToBase S hn = Spec.algebraMap S R := by
    rw [← Category.assoc, hxH, familyToFerrers_over_base]
  have hyBase : y ≫ isospectralToBase S hm = Spec.algebraMap S R := by
    rw [← Category.assoc, hyH, familyToFerrers_over_base]
  let b : Spec (CommRingCat.of R) ⟶ isospectralPair S hn hm :=
    pullback.lift x y (hxBase.trans hyBase.symm)
  have hbH : b ≫ isospectralPairToHilbert S hn hm = familyPairToFerrers (S := S) hn hm G H := by
    apply pullback.hom_ext <;> simp [b, hxH, hyH, Category.assoc]
  let W := isospectralPairDisjointOpen S hn hm
  let b' := IsOpenImmersion.lift W.ι b (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change (b ≫ isospectralPairToHilbert S hn hm) z ∈ disjointPairOpen S hn hm
    rw [hbH, ← familyPairToDisjointOpen_comp hn hm G H hC, Scheme.Hom.comp_apply]
    change _ ∈ (disjointPairOpen S hn hm :
      Set (pullback (C := Scheme.{u}) (ferrersToBase S hn) (ferrersToBase S hm)))
    rw [← Scheme.Opens.range_ι]
    exact ⟨_, rfl⟩)
  have hb' : b' ≫ W.ι = b := IsOpenImmersion.lift_fac _ _ _
  have hDisjoint : b' ≫ isospectralPairDisjointToHilbertOpen S hn hm =
      familyPairToDisjointOpen (S := S) hn hm G H hC := by
    apply (cancel_mono (disjointPairOpen S hn hm).ι).mp
    rw [Category.assoc, isospectralPairDisjointToHilbertOpen_comp_ι,
      ← Category.assoc, hb', hbH, familyPairToDisjointOpen_comp]
  refine ⟨b', isospectral_hom_ext S h ?_ ?_⟩
  · rw [isospectralPairUnion_toHilbert, isospectralPairUnionHilbertMap,
      ← Category.assoc, hDisjoint, familyPairToDisjointOpen_comp_globalUnionToFerrers]
    have hFam : G.disjointUnion H hC = chartAffineFamily f (by simp) := AffineFamily.ext hInf
    rw [hFam, chartAffineFamily_toFerrers, hH]
  · have hpBase : orderedPointOf S p ≫ orderedPointToBase S n =
      orderedPointOf S q ≫ orderedPointToBase S m := by simp
    have hbOrd : b ≫ isospectralPairToOrderedPoints S hn hm =
        pullback.lift (orderedPointOf S p) (orderedPointOf S q) hpBase := by
      apply pullback.hom_ext <;> simp [b, hxP, hyP, Category.assoc]
    rw [isospectralPairUnion_toOrderedPoints, isospectralPairUnionOrderedMap,
      ← Category.assoc b' W.ι, hb', ← Category.assoc, hbOrd,
      pullback_lift_orderedPoints_comp_orderedAppendMap, hP]

end QtSelection.Geometry.MonomialChart.Atlas
