import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AffinePair
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartPullback
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.StandardCharts

/-!
# Compatible Ferrers charts cover the consecutive nested incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S] {n m : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- A pair whose families admit the two given monomial bases factors through
the corresponding chart of the actual nested incidence. -/
theorem exists_nestedChartLift_of_monomialBases {R : Type u} [CommRing R] [Algebra S R]
    (hn : 0 < n) (hm : 0 < m) (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m) (h : G.ideal ≤ F.ideal)
    (hF : HasMonomialBasis (ferrersWords D) F.ideal) (hG : HasMonomialBasis (ferrersWords E) G.ideal) :
    ∃ f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (nestedChartRing S D E)),
      f ≫ nestedChartToGlobal S D E hn hm = nestedHilbertClassifying (S := S) F G h := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      let f := basisChartPoint (S := S) F D hF
      let g := basisChartPoint (S := S) G E hG
      let b : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (PairRing S D E)) :=
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.productMap f g).toRingHom)
      let a := nestedChartAmbientInclusion S D E hn hm
      let i := nestedHilbertInclusion S (n + 1) (m + 1)
      let l := nestedHilbertClassifying (S := S) F G h
      have hbl : b ≫ a = l ≫ i := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, nestedHilbertClassifying_fst]
          change b ≫ chartPairInclusion S D E hn hm ≫ pullback.fst _ _ =
            familyToFerrers (S := S) hn F
          rw [familyToFerrers_of_basis hn F D hF, chartPairInclusion_fst]
          dsimp only [b]
          rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          apply congrArg (fun u ↦ Spec.map (CommRingCat.ofHom u) ≫ ferrersChartInclusion S hn D)
          exact RingHom.ext (Algebra.TensorProduct.productMap_left_apply f g)
        · rw [Category.assoc, Category.assoc, nestedHilbertClassifying_snd]
          change b ≫ chartPairInclusion S D E hn hm ≫ pullback.snd _ _ =
            familyToFerrers (S := S) hm G
          rw [familyToFerrers_of_basis hm G E hG, chartPairInclusion_snd]
          dsimp only [b]
          rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          apply congrArg (fun u ↦ Spec.map (CommRingCat.ofHom u) ≫ ferrersChartInclusion S hm E)
          exact RingHom.ext (Algebra.TensorProduct.productMap_right_apply f g)
      let e := (exists_nestedChartPullbackIso S D E hn hm).choose
      refine ⟨pullback.lift b l hbl ≫ e.inv, ?_⟩
      change (pullback.lift b l hbl ≫ e.inv) ≫ e.hom ≫ pullback.snd a i = l
      rw [Category.assoc, e.inv_hom_id_assoc, pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_compatibleNestedChart_at_fieldPoint
    {K : Type u} [Field K] (hn : 0 < n)
    (q : Spec (CommRingCat.of K) ⟶ nestedHilbertScheme S n (n + 1)) :
    ∃ (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1)) (c : ℕ × ℕ),
      D.down.val.cells ⊆ E.down.val.cells ∧ E.down.val.cells \ D.down.val.cells = {c} ∧
      q (closedPoint K) ∈ Set.range (nestedChartToGlobal S D E hn (Nat.zero_lt_succ n)) := by
  let i := nestedHilbertInclusion S n (n + 1)
  let F := nestedHilbertFirstFamily S n (n + 1) (q ≫ i)
  let G := nestedHilbertSecondFamily S n (n + 1) (q ≫ i)
  have h : G.ideal ≤ F.ideal := by
    apply (nestedHilbertIdeal_le_ker_iff_contains S n (n + 1) (q ≫ i)).mp
    rw [← nestedHilbertInclusion_ker]
    exact q.le_ker_comp i
  let D := standardFerrersIndex F
  let E := standardFerrersIndex G
  obtain ⟨c, hc⟩ := standardFerrersIndex_nested_sdiff_singleton F G h
  let _ : Algebra S K :=
    (Spec.preimage (q ≫ nestedHilbertToBase S n (n + 1))).hom.toAlgebra
  have hq : q = nestedHilbertClassifying (S := S) F G h := by
    apply nestedHilbert_affinePoint_ext
    · rw [nestedHilbertClassifying_overBase]
      exact (Spec.map_preimage _).symm
    · exact (nestedHilbertClassifying_firstFamily (S := S) F G h).symm
    · exact (nestedHilbertClassifying_secondFamily (S := S) F G h).symm
  obtain ⟨f, hf⟩ := exists_nestedChartLift_of_monomialBases S hn (Nat.zero_lt_succ n) D E F G h
    (standardFerrersIndex_hasMonomialBasis F) (standardFerrersIndex_hasMonomialBasis G)
  refine ⟨D, E, c, standardFerrersIndex_nested F G h, hc, f (closedPoint K), ?_⟩
  rw [← Scheme.Hom.comp_apply, hf, ← hq]

/-- Each point of the consecutive nested scheme lies on a chart pair whose
larger diagram extends its smaller diagram by a single cell. -/
theorem exists_compatibleNestedChart_at (hn : 0 < n)
    (x : nestedHilbertScheme S n (n + 1)) :
    ∃ (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1)) (c : ℕ × ℕ),
      D.down.val.cells ⊆ E.down.val.cells ∧ E.down.val.cells \ D.down.val.cells = {c} ∧
      x ∈ Set.range (nestedChartToGlobal S D E hn (Nat.zero_lt_succ n)) := by
  let N := nestedHilbertScheme S n (n + 1)
  let Kx := N.residueField x
  let q : Spec (CommRingCat.of Kx) ⟶ N := N.fromSpecResidueField x
  have hq : q (closedPoint Kx) = x := Scheme.fromSpecResidueField_apply _ _
  rw [← hq]
  exact exists_compatibleNestedChart_at_fieldPoint S hn q

/-- The Ferrers chart pairs in which the larger diagram contains the smaller diagram. -/
abbrev CompatibleNestedFerrersPair (n : ℕ) :=
  {p : FerrersIndex.{u} n × FerrersIndex.{u} (n + 1) // p.1.down.val.cells ⊆ p.2.down.val.cells}

/-- An open cover of the consecutive incidence by compatible Ferrers chart pairs. -/
def compatibleNestedChartOpenCover (hn : 0 < n) : (nestedHilbertScheme S n (n + 1)).OpenCover := by
  refine Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (CompatibleNestedFerrersPair.{u} n)
    (fun p ↦ Spec (CommRingCat.of (nestedChartRing S p.val.1 p.val.2)))
    (fun p ↦ nestedChartToGlobal S p.val.1 p.val.2 hn (Nat.zero_lt_succ n)) ?_ (fun _ ↦ inferInstance)
  intro x
  obtain ⟨D, E, _, hDE, _, y, hy⟩ := exists_compatibleNestedChart_at S hn x
  exact ⟨⟨(D, E), hDE⟩, y, hy⟩

end QtSelection.Geometry.MonomialChart.Atlas
