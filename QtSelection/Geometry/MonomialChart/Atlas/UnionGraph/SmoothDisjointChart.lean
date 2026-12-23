import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothChart

/-!
# Disjoint affine opens of the union graph closure

A nonempty smooth affine chart meets the original disjoint graph in an open
subscheme of the product of its two input Hilbert charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable TraceBridge

universe u

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m} {F : FerrersIndex.{u} (n + m)}

private theorem familyInputPair_eq_pairChart
    (f : CoordinateRing K (ferrersWords D) →ₐ[K] R)
    (g : CoordinateRing K (ferrersWords E) →ₐ[K] R) :
    familyInputPair (S := K) hn hm (chartAffineFamily f (by simp)) (chartAffineFamily g (by simp)) =
      Spec.map (CommRingCat.ofHom (R := PairRing K D E) (S := R)
          (Algebra.TensorProduct.productMap f g).toRingHom) ≫ chartPairInclusion K D E hn hm := by
  apply pullback.hom_ext
  · rw [familyInputPair_fst, chartAffineFamily_toFerrers, Category.assoc, chartPairInclusion_fst,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a) ≫ ferrersChartInclusion K hn D)
    exact RingHom.ext (fun x ↦ (Algebra.TensorProduct.productMap_left_apply f g x).symm)
  · rw [familyInputPair_snd, chartAffineFamily_toFerrers, Category.assoc, chartPairInclusion_snd,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a) ≫ ferrersChartInclusion K hm E)
    exact RingHom.ext (fun x ↦ (Algebra.TensorProduct.productMap_right_apply f g x).symm)

/-- Every nonempty standard smooth affine chart of the closure contains an
affine open that is also open in the product of its two input charts. -/
theorem exists_affineOpen_into_disjoint_pair
    [Algebra.IsStandardSmooth K R] [Nontrivial R]
    (a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm h) [IsOpenImmersion a]
    (f : CoordinateRing K (ferrersWords D) →ₐ[K] R)
    (g : CoordinateRing K (ferrersWords E) →ₐ[K] R)
    (k : CoordinateRing K (ferrersWords F) →ₐ[K] R)
    (ha : a ≫ (globalUnionGraphMap K hn hm h).imageι =
      familyTriplePoint (S := K) hn hm h (chartAffineFamily f (by simp))
        (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp))) :
    ∃ (T : CommRingCat.{u}) (A : Algebra K T),
      letI := A
      ∃ b : R →ₐ[K] T,
        Nontrivial T ∧ Algebra.IsStandardSmooth K T ∧
        IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := R) (S := T) b.toRingHom)) ∧
        IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := PairRing K D E) (S := T)
          (b.comp (Algebra.TensorProduct.productMap f g)).toRingHom)) := by
  let G := globalUnionGraphMap K hn hm h
  let : IsOpenImmersion G.toImage := globalUnionGraph_toImage_isOpenImmersion hn hm h
  let W : (Spec (CommRingCat.of R)).Opens := a ⁻¹ᵁ G.toImage.opensRange
  have hDense : Dense (W : Set (Spec (CommRingCat.of R))) :=
    dense_preimage_range_toImage_of_isOpenImmersion G a
  have hSpec : Nonempty (Spec (CommRingCat.of R)) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial R)
  obtain ⟨x, hx⟩ := hDense.nonempty_iff.mpr hSpec
  let π := Spec.algebraMap K R
  let : Smooth π := by
    unfold π
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth.{u})]
    change (algebraMap K R).Smooth
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hxSmooth : x ∈ π.smoothLocus := by rw [π.smoothLocus_eq_top]; trivial
  obtain ⟨T, A, t, htStd, htOpen, ht, hxT, htW⟩ :=
    exists_standardSmoothAffine_neighborhood π x hxSmooth W hx
  let : Algebra K T := A
  let : IsOpenImmersion t := htOpen
  have hT : Nontrivial T := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨hxT.choose⟩
  let e := Spec.homEquivAlgHom (R := K) (A := R) (B := T)
  let b := e ⟨t, ht⟩
  have hb : Spec.map (CommRingCat.ofHom (R := R) (S := T) b.toRingHom) = t :=
    congrArg Subtype.val (e.symm_apply_apply ⟨t, ht⟩)
  have hRange : Set.range (t ≫ a) ⊆ Set.range G.toImage := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact htW ⟨y, rfl⟩
  let q := IsOpenImmersion.lift G.toImage (t ≫ a) hRange
  have hq : q ≫ G.toImage = t ≫ a := IsOpenImmersion.lift_fac _ _ _
  let : IsOpenImmersion q := by
    have : IsOpenImmersion (q ≫ G.toImage) := hq ▸ inferInstanceAs (IsOpenImmersion (t ≫ a))
    exact IsOpenImmersion.of_comp q G.toImage
  have hG : q ≫ G = (t ≫ a) ≫ G.imageι := by
    rw [← hq, Category.assoc, Scheme.Hom.toImage_imageι]
  have hBaseInput : a ≫ G.imageι ≫ pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h) =
      familyInputPair (S := K) hn hm (chartAffineFamily f (by simp))
        (chartAffineFamily g (by simp)) := by
    rw [← Category.assoc, ha, familyTriplePoint_fst]
  let φ := Spec.map (CommRingCat.ofHom (R := PairRing K D E) (S := T)
    (b.comp (Algebra.TensorProduct.productMap f g)).toRingHom)
  have hφ : φ ≫ chartPairInclusion K D E hn hm = q ≫ (disjointPairOpen K hn hm).ι := by
    calc
      _ = t ≫ familyInputPair (S := K) hn hm
          (chartAffineFamily f (by simp)) (chartAffineFamily g (by simp)) := by
        rw [familyInputPair_eq_pairChart hn hm f g, ← hb, ← Category.assoc,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl
      _ = ((t ≫ a) ≫ G.imageι) ≫ pullback.fst _ _ := by
        simp only [Category.assoc, hBaseInput]
      _ = _ := by
        rw [← hG, Category.assoc]
        exact congrArg (fun z ↦ q ≫ z) (globalUnionGraphMap_fst K hn hm h)
  let : IsOpenImmersion (chartPairInclusion K D E hn hm) :=
    (chartPairOpenCover K hn hm).map_prop (D, E)
  let : IsOpenImmersion (φ ≫ chartPairInclusion K D E hn hm) := by rw [hφ]; infer_instance
  refine ⟨T, A, b, hT, htStd, ?_, IsOpenImmersion.of_comp φ (chartPairInclusion K D E hn hm)⟩
  rw [hb]
  exact htOpen

end QtSelection.Geometry.MonomialChart.Atlas
