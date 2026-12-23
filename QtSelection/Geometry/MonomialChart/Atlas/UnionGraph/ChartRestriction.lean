import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.GlobalClosure

/-!
# Restriction of the global union graph to Ferrers chart pairs

The chart-level graph is the pullback of the global disjoint-union graph
along the corresponding ambient open immersion. The schematic image
restricts by the same pullback.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)

local notation "localToBase" => Spec.algebraMap S (PairRing S D E)

/-- The ambient open immersion over a pair of input Ferrers charts. -/
def chartPairGraphAmbientInclusion (h : 0 < n + m) :
    chartPairGraphAmbient S D E h ⟶ unionGraphAmbient S hn hm h :=
  pullback.map localToBase (ferrersToBase S h) (inputPairToBase S hn hm) (ferrersToBase S h)
    (chartPairInclusion S D E hn hm) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, chartPairInclusion_over_base]) (by simp)

instance (h : 0 < n + m) : IsOpenImmersion (chartPairGraphAmbientInclusion S hn hm D E h) := by
  let _ : IsOpenImmersion (chartPairInclusion S D E hn hm) :=
    (chartPairOpenCover S hn hm).map_prop (D, E)
  unfold chartPairGraphAmbientInclusion
  infer_instance

@[reassoc]
theorem chartPairGraphAmbientInclusion_fst (h : 0 < n + m) :
    chartPairGraphAmbientInclusion S hn hm D E h ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ chartPairInclusion S D E hn hm := by
  rw [chartPairGraphAmbientInclusion, pullback.lift_fst]

@[reassoc]
theorem chartPairGraphAmbientInclusion_snd (h : 0 < n + m) :
    chartPairGraphAmbientInclusion S hn hm D E h ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [chartPairGraphAmbientInclusion, pullback.lift_snd, Category.comp_id]

/-- The ambient chart is the base change of the global ambient over the input chart. -/
theorem chartPairGraphAmbientInclusion_isPullback (h : 0 < n + m) :
    IsPullback (chartPairGraphAmbientInclusion S hn hm D E h)
      (pullback.fst localToBase (ferrersToBase S h))
      (pullback.fst (inputPairToBase S hn hm) (ferrersToBase S h))
      (chartPairInclusion S D E hn hm) := by
  have outer : IsPullback (chartPairGraphAmbientInclusion S hn hm D E h ≫ pullback.snd _ _)
      (pullback.fst localToBase (ferrersToBase S h))
      (ferrersToBase S h) (chartPairInclusion S D E hn hm ≫ inputPairToBase S hn hm) := by
    rw [chartPairGraphAmbientInclusion_snd, chartPairInclusion_over_base]
    exact (IsPullback.of_hasPullback localToBase (ferrersToBase S h)).flip
  exact outer.of_right (chartPairGraphAmbientInclusion_fst S hn hm D E h)
    (IsPullback.of_hasPullback (inputPairToBase S hn hm) (ferrersToBase S h)).flip

theorem disjointPairChartInclusion_isPullback :
    IsPullback (disjointPairChartInclusion S hn hm (D, E))
      (chartPairDisjoint S D E).ι (disjointPairOpen S hn hm).ι
      (chartPairInclusion S D E hn hm) := by
  apply IsOpenImmersion.isPullback
  · exact (disjointPairChartInclusion_comp S hn hm (D, E)).symm
  · rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact disjointPairOpen_preimage S hn hm (D, E)

@[reassoc]
theorem chartPairUnionGraph_comp (h : 0 < n + m) :
    chartPairUnionGraph S D E h ≫ chartPairGraphAmbientInclusion S hn hm D E h =
      disjointPairChartInclusion S hn hm (D, E) ≫ globalUnionGraphMap S hn hm h := by
  apply pullback.hom_ext
  · rw [Category.assoc, chartPairGraphAmbientInclusion_fst,
      AffineFamily.unionGraphMap_fst_assoc, Category.assoc, globalUnionGraphMap_fst,
      disjointPairChartInclusion_comp]
  · rw [Category.assoc, chartPairGraphAmbientInclusion_snd,
      AffineFamily.unionGraphMap_snd, Category.assoc, globalUnionGraphMap_snd,
      globalUnionToFerrers_restrict]

/-- Pulling back the global graph to the ambient chart gives the chart graph. -/
theorem chartPairUnionGraph_isPullback (h : 0 < n + m) :
    IsPullback (chartPairUnionGraph S D E h) (disjointPairChartInclusion S hn hm (D, E))
      (chartPairGraphAmbientInclusion S hn hm D E h) (globalUnionGraphMap S hn hm h) := by
  have outer : IsPullback (disjointPairChartInclusion S hn hm (D, E))
      (chartPairUnionGraph S D E h ≫ pullback.fst _ _)
      (globalUnionGraphMap S hn hm h ≫ pullback.fst _ _) (chartPairInclusion S D E hn hm) := by
    rw [AffineFamily.unionGraphMap_fst, globalUnionGraphMap_fst]
    exact disjointPairChartInclusion_isPullback S hn hm D E
  exact (outer.of_bot (chartPairUnionGraph_comp S hn hm D E h).symm
    (chartPairGraphAmbientInclusion_isPullback S hn hm D E h)).flip

/-- Restriction of the defining ideal sheaf of the global schematic image. -/
theorem chartPairUnionGraph_ker [IsNoetherianRing S] (h : 0 < n + m) :
    (chartPairUnionGraph S D E h).ker =
      (globalUnionGraphMap S hn hm h).ker.comap (chartPairGraphAmbientInclusion S hn hm D E h) := by
  apply Scheme.IdealSheafData.ext
  funext W
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _
    (chartPairUnionGraph_isPullback S hn hm D E h) W

/-- The closure over the chart pair is the restriction of the global graph closure. -/
def chartPairUnionClosureIso [IsNoetherianRing S] (h : 0 < n + m) :
    chartPairUnionClosure S D E h ≅
      pullback (chartPairGraphAmbientInclusion S hn hm D E h)
        (globalUnionGraphMap S hn hm h).imageι :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme (chartPairUnionGraph_ker S hn hm D E h)) ≪≫
    (globalUnionGraphMap S hn hm h).ker.comapIso (chartPairGraphAmbientInclusion S hn hm D E h)

private theorem subscheme_eqToIso_comp {Y : Scheme.{u}} {I J : Y.IdealSheafData} (e : I = J) :
    (eqToIso (congrArg Scheme.IdealSheafData.subscheme e)).hom ≫ J.subschemeι = I.subschemeι := by
  subst J
  simp

/-- The identification of closures also identifies their embeddings in the chart ambient. -/
@[reassoc]
theorem chartPairUnionClosureIso_hom_fst [IsNoetherianRing S] (h : 0 < n + m) :
    (chartPairUnionClosureIso S hn hm D E h).hom ≫ pullback.fst _ _ =
      (chartPairUnionGraph S D E h).imageι := by
  rw [chartPairUnionClosureIso, Iso.trans_hom, Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst]
  exact subscheme_eqToIso_comp (chartPairUnionGraph_ker S hn hm D E h)

/-- The inclusion of the chart piece in the global union graph closure. -/
def chartPairUnionClosureInclusion [IsNoetherianRing S] (h : 0 < n + m) :
    chartPairUnionClosure S D E h ⟶ globalUnionGraphClosure S hn hm h :=
  (chartPairUnionClosureIso S hn hm D E h).hom ≫ pullback.snd _ _

instance [IsNoetherianRing S] (h : 0 < n + m) :
    IsOpenImmersion (chartPairUnionClosureInclusion S hn hm D E h) := by
  unfold chartPairUnionClosureInclusion
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
