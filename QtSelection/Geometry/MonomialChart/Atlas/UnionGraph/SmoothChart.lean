import QtSelection.Algebra.StandardSmoothReduced
import QtSelection.Geometry.GraphOpenClosure.StandardSmoothAffine
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothTangentIsotropy

/-!
# Standard smooth Ferrers charts of the graph closure

Every smooth point over a field has a reduced standard smooth affine
neighborhood where each of the three graph projections lands in one
Ferrers chart.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (K : Type u) [Field K] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

instance globalUnionGraphClosureToBase_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (globalUnionGraphClosureToBase K hn hm h) := by
  let : LocallyOfFiniteType (inputPairToBase K hn hm) := inferInstance
  unfold globalUnionGraphClosureToBase
  infer_instance

private theorem exists_chartPoint_of_range {R : Type u} [CommRing R] [Algebra K R]
    {N : ℕ} (hN : 0 < N) (D : FerrersIndex.{u} N)
    (a : Spec (CommRingCat.of R) ⟶ ferrersScheme K hN)
    (ha : a ≫ ferrersToBase K hN = Spec.algebraMap K R)
    (hr : Set.range a ⊆ Set.range (ferrersChartInclusion K hN D)) :
    ∃ f : CoordinateRing K (ferrersWords D) →ₐ[K] R,
      familyToFerrers hN (chartAffineFamily f (by simp)) = a := by
  let j := ferrersChartInclusion K hN D
  let b := IsOpenImmersion.lift j a hr
  have hb : b ≫ j = a := IsOpenImmersion.lift_fac j a hr
  have hbBase : b ≫ Spec.algebraMap K (CoordinateRing K (ferrersWords D)) =
      Spec.algebraMap K R := by
    change b ≫ chartToBase K (ferrersWords D) = _
    rw [← chartInGlued_comp_gluedToBase K ferrersWords (ferrersWords_hasOne hN) D]
    change b ≫ j ≫ ferrersToBase K hN = _
    rw [← Category.assoc, hb, ha]
  let e := Spec.homEquivAlgHom (R := K) (A := CoordinateRing K (ferrersWords D)) (B := R)
  let f := e ⟨b, hbBase⟩
  have hf : Spec.map (CommRingCat.ofHom f.toRingHom) = b :=
    congrArg Subtype.val (e.symm_apply_apply ⟨b, hbBase⟩)
  exact ⟨f, by rw [chartAffineFamily_toFerrers, hf, hb]⟩

/-- A smooth point of the actual closure over a field has a standard smooth
reduced affine neighborhood with three simultaneous Ferrers presentations. -/
theorem exists_standardSmoothFerrersChart_at_point
    (x : globalUnionGraphClosure K hn hm h)
    (hx : x ∈ (globalUnionGraphClosureToBase K hn hm h).smoothLocus) :
    ∃ (R : CommRingCat.{u}) (A : Algebra K R)
        (a : Spec R ⟶ globalUnionGraphClosure K hn hm h)
        (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m)),
      letI := A
      ∃ (f : CoordinateRing K (ferrersWords D) →ₐ[K] R)
        (g : CoordinateRing K (ferrersWords E) →ₐ[K] R)
        (k : CoordinateRing K (ferrersWords F) →ₐ[K] R),
        IsOpenImmersion a ∧ Algebra.IsStandardSmooth K R ∧ _root_.IsReduced R ∧
        x ∈ Set.range a ∧ a ≫ globalUnionGraphClosureToBase K hn hm h = Spec.algebraMap K R ∧
        a ≫ (globalUnionGraphMap K hn hm h).imageι =
          familyTriplePoint (S := K) hn hm h (chartAffineFamily f (by simp))
            (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp)) := by
  let G := globalUnionGraphMap K hn hm h
  let π := globalUnionGraphClosureToBase K hn hm h
  let s := inputPairToBase K hn hm
  let t := ferrersToBase K h
  let l := G.imageι ≫ pullback.fst s t ≫ pullback.fst (ferrersToBase K hn) (ferrersToBase K hm)
  let r := G.imageι ≫ pullback.fst s t ≫ pullback.snd (ferrersToBase K hn) (ferrersToBase K hm)
  let o := G.imageι ≫ pullback.snd s t
  have hl : l ≫ ferrersToBase K hn = π := by
    simpa only [l, π, globalUnionGraphClosureToBase, Category.assoc] using
      congrArg (fun z ↦ G.imageι ≫ z) (pullback.condition (f := s) (g := t))
  have hr : r ≫ ferrersToBase K hm = π := by
    calc
      r ≫ ferrersToBase K hm = l ≫ ferrersToBase K hn := by
        simp only [r, l, Category.assoc]
        rw [← pullback.condition (f := ferrersToBase K hn) (g := ferrersToBase K hm)]
      _ = π := hl
  have ho : o ≫ t = π := Category.assoc _ _ _
  obtain ⟨D, d, hd⟩ := chartInGlued_jointly_surjective K ferrersWords
    (ferrersWords_hasOne hn) (l x)
  obtain ⟨E, e, he⟩ := chartInGlued_jointly_surjective K ferrersWords
    (ferrersWords_hasOne hm) (r x)
  obtain ⟨F, b, hb⟩ := chartInGlued_jointly_surjective K ferrersWords
    (ferrersWords_hasOne h) (o x)
  let Wl := l ⁻¹ᵁ (ferrersChartInclusion K hn D).opensRange
  let Wr := r ⁻¹ᵁ (ferrersChartInclusion K hm E).opensRange
  let Wo := o ⁻¹ᵁ (ferrersChartInclusion K h F).opensRange
  let W := (Wl ⊓ Wr) ⊓ Wo
  have hxW : x ∈ W := ⟨⟨⟨d, hd⟩, ⟨e, he⟩⟩, ⟨b, hb⟩⟩
  obtain ⟨R, A, a, hstd, ha, haBase, hxa, hW⟩ :=
    exists_standardSmoothAffine_neighborhood π x hx W hxW
  let : Algebra K R := A
  let : Algebra.IsStandardSmooth K R := hstd
  have hLBase : (a ≫ l) ≫ ferrersToBase K hn = Spec.algebraMap K R := by
    rw [Category.assoc, hl, haBase]
  have hRBase : (a ≫ r) ≫ ferrersToBase K hm = Spec.algebraMap K R := by
    rw [Category.assoc, hr, haBase]
  have hOBase : (a ≫ o) ≫ ferrersToBase K h = Spec.algebraMap K R := by
    rw [Category.assoc, ho, haBase]
  have hLRange : Set.range (a ≫ l) ⊆ Set.range (ferrersChartInclusion K hn D) := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact ((hW ⟨z, rfl⟩).1.1)
  have hRRange : Set.range (a ≫ r) ⊆ Set.range (ferrersChartInclusion K hm E) := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact ((hW ⟨z, rfl⟩).1.2)
  have hORange : Set.range (a ≫ o) ⊆ Set.range (ferrersChartInclusion K h F) := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact ((hW ⟨z, rfl⟩).2)
  obtain ⟨f, hf⟩ := exists_chartPoint_of_range K hn D (a ≫ l) hLBase hLRange
  obtain ⟨g, hg⟩ := exists_chartPoint_of_range K hm E (a ≫ r) hRBase hRRange
  obtain ⟨k, hk⟩ := exists_chartPoint_of_range K h F (a ≫ o) hOBase hORange
  refine ⟨R, A, a, D, E, F, f, g, k, ha, hstd, isReduced_of_isStandardSmooth K R,
    hxa, haBase, ?_⟩
  apply pullback.hom_ext
  · simp only [familyTriplePoint_fst]
    apply pullback.hom_ext
    · simpa only [Category.assoc, familyInputPair_fst, l] using hf.symm
    · simpa only [Category.assoc, familyInputPair_snd, r] using hg.symm
  · simpa only [Category.assoc, familyTriplePoint_snd, o] using hk.symm

end QtSelection.Geometry.MonomialChart.Atlas
