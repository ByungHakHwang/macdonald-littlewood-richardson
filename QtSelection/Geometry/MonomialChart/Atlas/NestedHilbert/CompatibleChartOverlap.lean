import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartSmoothReduction

/-!
# Principal opens on the overlaps of nested Ferrers charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

set_option backward.isDefEq.respectTransparency false

variable (S : Type u) [CommRing S] {n m : ℕ}

/-- The preimage of the second Ferrers chart is the principal open where
its monomial basis becomes a basis in the first chart. -/
theorem ferrersChart_preimage_opensRange (hn : 0 < n) (D E : FerrersIndex.{u} n) :
    ferrersChartInclusion S hn D ⁻¹ᵁ (ferrersChartInclusion S hn E).opensRange =
      PrimeSpectrum.basicOpen (overlapDeterminant S (ferrersWords D) (ferrersWords E)) := by
  let G := glueData S ferrersWords (ferrersWords_hasOne hn)
  have hG : IsPullback (G.f D E) (G.t D E ≫ G.f E D) (G.ι D) (G.ι E) :=
    IsPullback.of_isLimit (G.vPullbackConeIsLimit D E)
  have hP : IsPullback (inclusion S (ferrersWords D) (ferrersWords E))
      (transition S (ferrersWords D) (ferrersWords E) ≫ inclusion S (ferrersWords E) (ferrersWords D))
      (ferrersChartInclusion S hn D) (ferrersChartInclusion S hn E) := hG
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hP.flip
    (⊤ : (chart S (ferrersWords E)).Opens)
  have hRange : (inclusion S (ferrersWords D) (ferrersWords E)).opensRange =
      ferrersChartInclusion S hn D ⁻¹ᵁ (ferrersChartInclusion S hn E).opensRange := by
    simpa only [Opens.map_top, Scheme.Hom.image_top_eq_opensRange] using h
  rw [← hRange, inclusion_opensRange]

variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (hn : 0 < n) (hm : 0 < m)

private theorem range_chartPairInclusion :
    Set.range (chartPairInclusion S D E hn hm) =
      (pullback.fst (ferrersToBase S hn) (ferrersToBase S hm)) ⁻¹'
          Set.range (ferrersChartInclusion S hn D) ∩
      (pullback.snd (ferrersToBase S hn) (ferrersToBase S hm)) ⁻¹'
          Set.range (ferrersChartInclusion S hm E) := by
  let B := CoordinateRing S (ferrersWords D)
  let C := CoordinateRing S (ferrersWords E)
  let j₁ := ferrersChartInclusion S hn D
  let j₂ := ferrersChartInclusion S hm E
  let f := ferrersToBase S hn
  let g := ferrersToBase S hm
  let b := Spec.algebraMap S B
  let c := Spec.algebraMap S C
  have hb : b ≫ 𝟙 _ = j₁ ≫ f := by
    rw [Category.comp_id]
    exact (chartInGlued_comp_gluedToBase S ferrersWords (ferrersWords_hasOne hn) D).symm
  have hc : c ≫ 𝟙 _ = j₂ ≫ g := by
    rw [Category.comp_id]
    exact (chartInGlued_comp_gluedToBase S ferrersWords (ferrersWords_hasOne hm) E).symm
  let e := (pullbackSpecIso S B C).symm
  let j := pullback.map b c f g j₁ j₂ (𝟙 _) hb hc
  have hJ : chartPairInclusion S D E hn hm = e.hom ≫ j := by
    apply pullback.hom_ext
    · rw [chartPairInclusion_fst, Category.assoc, pullback.lift_fst, ← Category.assoc]
      exact congrArg (· ≫ j₁) (pullbackSpecIso_inv_fst S B C).symm
    · rw [chartPairInclusion_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
      exact congrArg (· ≫ j₂) (pullbackSpecIso_inv_snd S B C).symm
  have hrange : Set.range e.hom = Set.univ := by
    apply Set.range_eq_univ.mpr
    intro x
    exact ⟨e.inv x, congr($(e.inv_hom_id) x)⟩
  rw [hJ, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hrange, Set.image_univ]
  exact Scheme.Pullback.range_map b c f g j₁ j₂ (𝟙 _) hb hc

private theorem nestedChartToGlobal_opensRange :
    (nestedChartToGlobal S D E hn hm).opensRange =
      (nestedHilbertInclusion S n m) ⁻¹ᵁ (nestedChartAmbientInclusion S D E hn hm).opensRange := by
  let q := nestedChartInclusion S D E
  let j := nestedChartAmbientInclusion S D E hn hm
  let p := nestedHilbertInclusion S n m
  let e := (exists_nestedChartPullbackIso S D E hn hm).choose
  have h : IsPullback q (nestedChartToGlobal S D E hn hm) j p :=
    IsPullback.of_iso_pullback ⟨(nestedChartToGlobal_inclusion S D E hn hm).symm⟩ e
      (exists_nestedChartPullbackIso S D E hn hm).choose_spec rfl
  simpa only [Opens.map_top, Scheme.Hom.image_top_eq_opensRange] using
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h (⊤ : (Spec (CommRingCat.of (PairRing S D E))).Opens)

variable (D' : FerrersIndex.{u} n) (E' : FerrersIndex.{u} m)

/-- The product of the two monomial basis-change determinants cuts out the
common open on one nested Ferrers chart. -/
def nestedChartOverlapDeterminant : nestedChartRing S D E :=
  let l : CoordinateRing S (ferrersWords D) →ₐ[S] PairRing S D E := Algebra.TensorProduct.includeLeft
  let r : CoordinateRing S (ferrersWords E) →ₐ[S] PairRing S D E := Algebra.TensorProduct.includeRight
  nestedChartQuotient S D E
    (l (overlapDeterminant S (ferrersWords D) (ferrersWords D')) *
      r (overlapDeterminant S (ferrersWords E) (ferrersWords E')))

/-- In the affine source of a nested chart, the overlap with any second
nested chart is the principal open of the two basis determinants. -/
theorem nestedChart_preimage_opensRange :
    (nestedChartToGlobal S D E hn hm) ⁻¹ᵁ (nestedChartToGlobal S D' E' hn hm).opensRange =
      PrimeSpectrum.basicOpen (nestedChartOverlapDeterminant S D E D' E') := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      let p := nestedHilbertInclusion S (n + 1) (m + 1)
      let j := nestedChartToGlobal S D E hn hm
      let q := nestedChartInclusion S D E
      let a := chartPairInclusion S D E hn hm
      let a' := chartPairInclusion S D' E' hn hm
      let : IsOpenImmersion a' := (chartPairOpenCover S hn hm).map_prop (D', E')
      let p₁ := pullback.fst (ferrersToBase S hn) (ferrersToBase S hm)
      let p₂ := pullback.snd (ferrersToBase S hn) (ferrersToBase S hm)
      have ha' : a'.opensRange =
          p₁ ⁻¹ᵁ (ferrersChartInclusion S hn D').opensRange ⊓
            p₂ ⁻¹ᵁ (ferrersChartInclusion S hm E').opensRange :=
        Opens.ext (range_chartPairInclusion S D' E' hn hm)
      have h : j ≫ p = q ≫ a := nestedChartToGlobal_inclusion S D E hn hm
      rw [nestedChartToGlobal_opensRange, ← Scheme.Hom.comp_preimage, h]
      change (q ≫ a) ⁻¹ᵁ a'.opensRange = _
      rw [ha', Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
        Category.assoc q a p₁, Category.assoc q a p₂, chartPairInclusion_fst, chartPairInclusion_snd,
        Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
        Scheme.Hom.comp_preimage, ferrersChart_preimage_opensRange, ferrersChart_preimage_opensRange]
      let Q := Spec.map (CommRingCat.ofHom (R := PairRing S D E) (S := nestedChartRing S D E)
        (nestedChartQuotient S D E).toRingHom)
      rw [show q = Q from rfl]
      dsimp only [Q]
      rw [SpecMap_preimage_basicOpen, SpecMap_preimage_basicOpen, SpecMap_preimage_basicOpen,
        SpecMap_preimage_basicOpen, ← PrimeSpectrum.basicOpen_mul]
      simp only [nestedChartOverlapDeterminant, map_mul]
      rfl

end QtSelection.Geometry.MonomialChart.Atlas
