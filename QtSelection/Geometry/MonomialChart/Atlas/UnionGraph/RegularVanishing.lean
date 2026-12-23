import QtSelection.Geometry.GraphOpenClosure.DensePrincipalOpen
import QtSelection.Geometry.GraphOpenClosure.OpenImage
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.AffineConverse
import QtSelection.Geometry.MonomialTangent.TraceBridge.DenseVanishing

/-!
# Isotropy on standard smooth affine charts of the union graph closure

The signed regular two-form vanishes on each reduced standard smooth
affine open of the schematic union graph closure on which the three
projections are expressed in Ferrers charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable TraceBridge

universe u

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
variable [IsNoetherianRing S] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The global disjoint-union graph is an open subscheme of its schematic closure. -/
theorem globalUnionGraph_toImage_isOpenImmersion :
    IsOpenImmersion (globalUnionGraphMap S hn hm h).toImage := by
  let : (ferrersScheme S h).IsSeparated := ⟨by
    rw [← terminal.comp_from (ferrersToBase S h)]
    infer_instance⟩
  let hBase := (globalUnionToFerrers_over_base S hn hm h).symm
  let : QuasiCompact (openGraph (disjointPairOpen S hn hm).ι
      (inputPairToBase S hn hm) (ferrersToBase S h) (globalUnionToFerrers S hn hm h) hBase) :=
    inferInstanceAs (QuasiCompact (globalUnionGraphMap S hn hm h))
  exact openGraph_toImage_isOpenImmersion (disjointPairOpen S hn hm).ι
    (inputPairToBase S hn hm) (ferrersToBase S h) (globalUnionToFerrers S hn hm h) hBase

omit [IsNoetherianRing S] in
private theorem chartFamilyTriplePoint_natural {T : Type u} [CommRing T] [Algebra S T]
    {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m} {K : FerrersIndex.{u} (n + m)}
    (b : R →ₐ[S] T) (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
    (g : CoordinateRing S (ferrersWords E) →ₐ[S] R)
    (k : CoordinateRing S (ferrersWords K) →ₐ[S] R) :
    familyTriplePoint (S := S) hn hm h (chartAffineFamily (b.comp f) (by simp))
        (chartAffineFamily (b.comp g) (by simp)) (chartAffineFamily (b.comp k) (by simp)) =
      Spec.map (CommRingCat.ofHom (R := R) (S := T) b.toRingHom) ≫
        familyTriplePoint (S := S) hn hm h (chartAffineFamily f (by simp))
          (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp)) := by
  obtain ⟨_, hF⟩ := ferrersWords_hasOne hn D
  obtain ⟨_, hG⟩ := ferrersWords_hasOne hm E
  obtain ⟨_, hK⟩ := ferrersWords_hasOne h K
  rw [chartAffineFamily_comp b f _ hF, chartAffineFamily_comp b g _ hG,
    chartAffineFamily_comp b k _ hK]
  exact familyTriplePoint_natural hn hm h _ _ _ b

/-- The signed form vanishes on an actual reduced standard smooth affine open
of the closure. The three coordinate maps describe its three projections. -/
theorem signed_regularTraceForm_eq_zero_on_unionGraphClosure
    [IsReduced R] [Algebra.IsStandardSmooth S R]
    {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m} {K : FerrersIndex.{u} (n + m)}
    (a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure S hn hm h) [IsOpenImmersion a]
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
    (g : CoordinateRing S (ferrersWords E) →ₐ[S] R)
    (k : CoordinateRing S (ferrersWords K) →ₐ[S] R)
    (ha : a ≫ (globalUnionGraphMap S hn hm h).imageι =
      familyTriplePoint (S := S) hn hm h (chartAffineFamily f (by simp))
        (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp))) :
    pullbackRegularChartTraceForm f + pullbackRegularChartTraceForm g -
      pullbackRegularChartTraceForm k = 0 := by
  let G := globalUnionGraphMap S hn hm h
  let : IsOpenImmersion G.toImage := globalUnionGraph_toImage_isOpenImmersion hn hm h
  let W : Set (PrimeSpectrum R) := a ⁻¹' Set.range G.toImage
  have hW : IsOpen W := (IsOpenImmersion.isOpen_range G.toImage).preimage a.continuous
  have hDense : Dense W :=
    dense_preimage_range_toImage_of_isOpenImmersion (globalUnionGraphMap S hn hm h) a
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing S R
  obtain ⟨r, hr, hrW⟩ := exists_dense_basicOpen_subset hW hDense
  have hRange : Set.range (principalMap r ≫ a) ⊆ Set.range G.toImage := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    apply hrW
    rw [← principalMap_opensRange]
    exact ⟨x, rfl⟩
  let q := IsOpenImmersion.lift G.toImage (principalMap r ≫ a) hRange
  have hq : q ≫ G.toImage = principalMap r ≫ a :=
    IsOpenImmersion.lift_fac G.toImage (principalMap r ≫ a) hRange
  let T := Localization.Away r
  let rt : Algebra R T := inferInstance
  let st : Algebra S T := ((algebraMap R T).comp (algebraMap S R)).toAlgebra
  let : Algebra R T := rt
  let : Algebra S T := st
  let : SMul R T := rt.toSMul
  let : SMul S T := st.toSMul
  let : IsScalarTower S R T :=
    IsScalarTower.of_algebraMap_eq' (R := S) (S := R) (A := T) rfl
  let b : R →ₐ[S] T := IsScalarTower.toAlgHom S R T
  have hb : Spec.map (CommRingCat.ofHom (R := R) (S := T) b.toRingHom) = principalMap r := rfl
  have hnatural := chartFamilyTriplePoint_natural hn hm h b f g k
  rw [hb] at hnatural
  have hqG : q ≫ G =
      familyTriplePoint (S := S) hn hm h (chartAffineFamily (b.comp f) (by simp))
        (chartAffineFamily (b.comp g) (by simp)) (chartAffineFamily (b.comp k) (by simp)) := by
    rw [hnatural, ← ha]
    change q ≫ G = principalMap r ≫ a ≫ G.imageι
    rw [← Category.assoc, ← hq, Category.assoc, Scheme.Hom.toImage_imageι]
  obtain ⟨hc, hk⟩ := chartIdeals_of_familyTriplePoint_factor hn hm h
    (b.comp f) (b.comp g) (b.comp k) q hqG
  exact signed_pullbackRegularChartTraceForm_eq_zero_of_dense_basicOpen
    (T := T) f g k r hr hc hk

end QtSelection.Geometry.MonomialChart.Atlas
