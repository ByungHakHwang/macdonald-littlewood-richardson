import QtSelection.Geometry.MonomialChart.Atlas.AffinePoint

/-!
# Local ideals of a morphism into the Ferrers scheme

A morphism from an affine scheme into the glued scheme factors locally through
a Ferrers chart. The ideals from any two such factorizations agree after
localization at the product of the principal-open elements.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] {n : ℕ}

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A chart point on a principal neighborhood of a prime. -/
structure PrincipalChartPoint (S : Type u) [CommRing S] [Algebra S R] (n : ℕ)
    (p : PrimeSpectrum R) where
  r : R
  notMem : r ∉ p.asIdeal
  D : FerrersIndex.{u} n
  point : CoordinateRing S (ferrersWords D) →ₐ[S] Localization.Away r

/-- The chart point is the restriction of the given morphism to its principal neighborhood. -/
def PrincipalChartPoint.Factors {p : PrimeSpectrum R} (a : PrincipalChartPoint S n p)
    (hn : 0 < n) (f : Spec (CommRingCat.of R) ⟶ ferrersScheme S hn) : Prop :=
  Spec.map (CommRingCat.ofHom a.point.toRingHom) ≫ ferrersChartInclusion S hn a.D =
    principalMap a.r ≫ f

/-- An affine morphism to the Ferrers scheme lies locally in a Ferrers chart,
and its local ring map preserves the given coefficient algebra. -/
theorem exists_principalChartPoint (hn : 0 < n)
    (f : Spec (CommRingCat.of R) ⟶ ferrersScheme S hn)
    (hf : f ≫ ferrersToBase S hn = Spec.map (CommRingCat.ofHom (algebraMap S R)))
    (p : PrimeSpectrum R) : ∃ a : PrincipalChartPoint S n p, a.Factors hn f := by
  obtain ⟨D, y, hy⟩ := chartInGlued_jointly_surjective S ferrersWords (ferrersWords_hasOne hn) (f p)
  let j := ferrersChartInclusion S hn D
  let U := f ⁻¹ᵁ j.opensRange
  have hp : p ∈ U := ⟨y, hy⟩
  obtain ⟨_, ⟨r, rfl⟩, hr, hSub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp U.2 p hp
  have hr' : r ∉ p.asIdeal := (PrimeSpectrum.mem_basicOpen r p).mp hr
  have hRange : Set.range (principalMap r ≫ f) ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    apply hSub
    have hx : (principalMap r) x ∈ (principalMap r).opensRange := ⟨x, rfl⟩
    change (principalMap r) x ∈ PrimeSpectrum.basicOpen (R := R) r
    exact (congrArg (fun V : (Spec (CommRingCat.of R)).Opens ↦ (principalMap r) x ∈ V)
      (principalMap_opensRange r)).mp hx
  let q := IsOpenImmersion.lift j (principalMap r ≫ f) hRange
  have hq : q ≫ j = principalMap r ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hBase : q ≫ Spec.algebraMap S (CoordinateRing S (ferrersWords D)) =
      Spec.algebraMap S (Localization.Away r) := by
    change q ≫ chartToBase S (ferrersWords D) = _
    rw [← chartInGlued_comp_gluedToBase S ferrersWords (ferrersWords_hasOne hn) D]
    change q ≫ j ≫ ferrersToBase S hn = _
    rw [← Category.assoc, hq, Category.assoc, hf, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let q' := Spec.homEquivAlgHom ⟨q, hBase⟩
  have hMap : Spec.map (CommRingCat.ofHom q'.toRingHom) = q :=
    congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply ⟨q, hBase⟩)
  refine ⟨⟨r, hr', D, q'⟩, ?_⟩
  change Spec.map (CommRingCat.ofHom q'.toRingHom) ≫ j = principalMap r ≫ f
  rw [hMap, hq]

/-- A finite principal-open cover suffices for the local chart points of an affine morphism. -/
theorem exists_finite_principal_subcover {J : Type u} (r : J → R)
    (h : ∀ p : PrimeSpectrum R, ∃ j : J, r j ∉ p.asIdeal) :
    ∃ t : Finset J, Ideal.span (Set.range (fun j : ↥t ↦ r j.val)) = ⊤ := by
  let U (j : J) := PrimeSpectrum.basicOpen (r j)
  have hCover : Set.univ ⊆ ⋃ j, (U j : Set (PrimeSpectrum R)) := by
    intro p _
    obtain ⟨j, hj⟩ := h p
    exact Set.mem_iUnion.mpr ⟨j, (PrimeSpectrum.mem_basicOpen _ _).mpr hj⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p ↦ (U p : Set (PrimeSpectrum R))) (fun p ↦ (U p).2) hCover
  refine ⟨t, PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp (top_unique ?_)⟩
  intro p _
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ p))
  obtain ⟨hqt, hpq⟩ := Set.mem_iUnion.mp hq
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨q, hqt⟩, hpq⟩

/-- A finite collection of principal chart factorizations covers the source of the morphism. -/
theorem exists_finite_principalChartPoints (hn : 0 < n)
    (f : Spec (CommRingCat.of R) ⟶ ferrersScheme S hn)
    (hf : f ≫ ferrersToBase S hn = Spec.map (CommRingCat.ofHom (algebraMap S R))) :
    ∃ (t : Finset (PrimeSpectrum R)) (a : ∀ p : ↥t, PrincipalChartPoint S n p.val),
      (∀ p, (a p).Factors hn f) ∧ Ideal.span (Set.range (fun p ↦ (a p).r)) = ⊤ := by
  choose a ha using exists_principalChartPoint hn f hf
  obtain ⟨t, ht⟩ := exists_finite_principal_subcover (fun p ↦ (a p).r)
    (fun p ↦ ⟨p, (a p).notMem⟩)
  exact ⟨t, fun p ↦ a p.val, fun p ↦ ha p.val, ht⟩

/-- The open cover of an affine scheme corresponding to a spanning list of principal elements. -/
abbrev principalCoverOfSpanEqTop {J : Type u} (r : J → R)
    (hr : Ideal.span (Set.range r) = ⊤) : (Spec (CommRingCat.of R)).OpenCover where
  I₀ := J
  X j := Spec (CommRingCat.of (Localization.Away (r j)))
  f j := principalMap (r j)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun _ ↦ inferInstance⟩
    intro p
    have hp : p ∈ ⨆ j, PrimeSpectrum.basicOpen (r j) := by
      rw [PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hr]
      trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    use j
    have hRange : p ∈ (principalMap (r j)).opensRange := by
      rw [principalMap_opensRange]
      exact hj
    exact hRange

/-- The two local plane ideals agree on the intersection of their neighborhoods. -/
theorem PrincipalChartPoint.ideal_compatible {hn : 0 < n}
    {f : Spec (CommRingCat.of R) ⟶ ferrersScheme S hn} {p q : PrimeSpectrum R}
    (a : PrincipalChartPoint S n p) (b : PrincipalChartPoint S n q)
    (ha : a.Factors hn f) (hb : b.Factors hn f) :
    (homEquivChartIdeal a.point).val.map (MvPolynomial.map (firstPrincipalRestriction a.r b.r)) =
      (homEquivChartIdeal b.point).val.map (MvPolynomial.map (secondPrincipalRestriction a.r b.r)) := by
  let k := firstPrincipalAlgHom (S := S) a.r b.r
  let l := secondPrincipalAlgHom (S := S) a.r b.r
  obtain ⟨_, hA⟩ := ferrersWords_hasOne hn a.D
  obtain ⟨_, hB⟩ := ferrersWords_hasOne hn b.D
  change (homEquivChartIdeal a.point).val.map (MvPolynomial.map k.toRingHom) =
    (homEquivChartIdeal b.point).val.map (MvPolynomial.map l.toRingHom)
  rw [← homEquivChartIdeal_comp k a.point hA, ← homEquivChartIdeal_comp l b.point hB]
  apply ideal_eq_of_pointInGlued_eq
  have hPa : Spec.map (CommRingCat.ofHom (k.comp a.point).toRingHom) =
      Spec.map (CommRingCat.ofHom k.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.point.toRingHom) := by
    change Spec.map (CommRingCat.ofHom (k.toRingHom.comp a.point.toRingHom)) = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have hPb : Spec.map (CommRingCat.ofHom (l.comp b.point).toRingHom) =
      Spec.map (CommRingCat.ofHom l.toRingHom) ≫ Spec.map (CommRingCat.ofHom b.point.toRingHom) := by
    change Spec.map (CommRingCat.ofHom (l.toRingHom.comp b.point.toRingHom)) = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  unfold PrincipalChartPoint.Factors at ha hb
  rw [hPa, hPb, Category.assoc, Category.assoc, ha, hb, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom
      ((firstPrincipalRestriction a.r b.r).comp (algebraMap R (Localization.Away a.r)))) ≫ f =
    Spec.map (CommRingCat.ofHom
      ((secondPrincipalRestriction a.r b.r).comp (algebraMap R (Localization.Away b.r)))) ≫ f
  rw [firstPrincipalRestriction_comp, secondPrincipalRestriction_comp]

end QtSelection.Geometry.MonomialChart.Atlas
