import QtSelection.Geometry.MonomialChart.Atlas.Ferrers

/-!
# Affine families give points of the Ferrers scheme

Choose a principal-open Ferrers basis at each prime. On the intersection of
two selected principal opens, both chart points describe the same quotient
ideal, so their maps into the glued scheme agree.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable
open QuadraticChart (PlaneVar)

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]

/-- Two chart points defining the same plane ideal give the same map to the glued scheme. -/
theorem pointInGlued_eq_of_ideal_eq {J : Type u} (words : J → ι → ℕ × ℕ)
    (hasOne : ∀ j, ∃ i, words j i = (0, 0)) {i j : J}
    (f : CoordinateRing S (words i) →ₐ[S] R) (g : CoordinateRing S (words j) →ₐ[S] R)
    (h : (homEquivChartIdeal f).val = (homEquivChartIdeal g).val) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ chartInGlued S words hasOne i =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ chartInGlued S words hasOne j := by
  let w := words i
  let v := words j
  have hUnit : IsUnit (f (overlapDeterminant S w v)) := (overlap_iff f v).mpr
    (h ▸ (homEquivChartIdeal g).property)
  let l : OverlapRing S w v →ₐ[S] R :=
    { __ := IsLocalization.Away.lift (overlapDeterminant S w v) hUnit
      commutes' := fun r ↦ by
        change IsLocalization.Away.lift (overlapDeterminant S w v) hUnit
          (algebraMap (CoordinateRing S w) (OverlapRing S w v)
            (algebraMap S (CoordinateRing S w) r)) = _
        rw [IsLocalization.Away.lift_eq]
        exact f.commutes r }
  have hLeft : l.comp (overlapInclusion S w v) = f := by
    apply AlgHom.toRingHom_injective
    exact IsLocalization.Away.lift_comp (S := OverlapRing S w v)
      (overlapDeterminant S w v) hUnit
  obtain ⟨i₀, hi₀⟩ := hasOne i
  obtain ⟨j₀, hj₀⟩ := hasOne j
  have hRight : l.comp (otherChartOnOverlap S w v) = g := by
    apply homEquivChartIdeal.injective
    apply Subtype.ext
    rw [homEquivChartIdeal_comp _ _ hj₀, otherChartOnOverlap_ideal,
      ← homEquivChartIdeal_comp _ _ hi₀, hLeft, h]
  let p := Spec.map (CommRingCat.ofHom l.toRingHom)
  have hProjLeft : p ≫ inclusion S w v = Spec.map (CommRingCat.ofHom f.toRingHom) := by
    dsimp only [p, inclusion]
    rw [spec_algHom_comp, hLeft]
  have hProjRight : p ≫ (transition S w v ≫ inclusion S v w) =
      Spec.map (CommRingCat.ofHom g.toRingHom) := by
    rw [transition_comp_inclusion]
    dsimp only [p]
    rw [spec_algHom_comp, hRight]
  calc
    _ = p ≫ inclusion S w v ≫ chartInGlued S words hasOne i := by
      rw [← Category.assoc, hProjLeft]
    _ = p ≫ transition S w v ≫ inclusion S v w ≫ chartInGlued S words hasOne j :=
      congrArg (fun q ↦ p ≫ q) ((glueData S words hasOne).glue_condition i j).symm
    _ = _ := by rw [← Category.assoc (transition S w v), ← Category.assoc, hProjRight]

/-- The two chart points describe the same ideal whenever they agree in the glued scheme. -/
theorem ideal_eq_of_pointInGlued_eq {J : Type u} (words : J → ι → ℕ × ℕ)
    (hasOne : ∀ j, ∃ i, words j i = (0, 0)) {i j : J}
    (f : CoordinateRing S (words i) →ₐ[S] R) (g : CoordinateRing S (words j) →ₐ[S] R)
    (h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ chartInGlued S words hasOne i =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ chartInGlued S words hasOne j) :
    (homEquivChartIdeal f).val = (homEquivChartIdeal g).val := by
  let w := words i
  let v := words j
  let G := glueData S words hasOne
  let L := G.vPullbackConeIsLimit i j
  let f' := Spec.map (CommRingCat.ofHom f.toRingHom)
  let g' := Spec.map (CommRingCat.ofHom g.toRingHom)
  let t : Spec (CommRingCat.of R) ⟶ overlap S w v := PullbackCone.IsLimit.lift L f' g' h
  have hLeft : t ≫ inclusion S w v = f' := PullbackCone.IsLimit.lift_fst L f' g' h
  have hRight : t ≫ (transition S w v ≫ inclusion S v w) = g' :=
    PullbackCone.IsLimit.lift_snd L f' g' h
  let k := (Spec.preimage t).hom
  have ht : Spec.map (CommRingCat.ofHom k) = t := Spec.map_preimage t
  have hKLeft : k.comp (overlapInclusion S w v).toRingHom = f.toRingHom := by
    have e : Spec.map (CommRingCat.ofHom (k.comp (overlapInclusion S w v).toRingHom)) = f' := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ht]
      exact hLeft
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  have hKRight : k.comp (otherChartOnOverlap S w v).toRingHom = g.toRingHom := by
    have e : Spec.map (CommRingCat.ofHom (k.comp (otherChartOnOverlap S w v).toRingHom)) = g' := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ht, ← transition_comp_inclusion]
      exact hRight
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  let a : OverlapRing S w v →ₐ[S] R :=
    { __ := k
      commutes' := fun c ↦ by
        rw [← (overlapInclusion S w v).commutes c]
        exact (DFunLike.congr_fun hKLeft (algebraMap S (CoordinateRing S w) c)).trans
          (f.commutes c) }
  have hA : a.comp (overlapInclusion S w v) = f := AlgHom.toRingHom_injective hKLeft
  have hB : a.comp (otherChartOnOverlap S w v) = g := AlgHom.toRingHom_injective hKRight
  obtain ⟨_, hi⟩ := hasOne i
  obtain ⟨_, hj⟩ := hasOne j
  rw [← hA, ← hB, homEquivChartIdeal_comp _ _ hi, homEquivChartIdeal_comp _ _ hj,
    otherChartOnOverlap_ideal]

variable {n : ℕ}

/-- The affine chart point of a family with a specified Ferrers basis. -/
def basisChartPoint (F : AffineFamily PlaneVar R n) (D : FerrersIndex.{u} n)
    (h : HasMonomialBasis (ferrersWords D) F.ideal) :
    CoordinateRing S (ferrersWords D) →ₐ[S] R :=
  homEquivChartIdeal.symm ⟨F.ideal, h⟩

theorem basisChartPoint_ideal (F : AffineFamily PlaneVar R n) (D : FerrersIndex.{u} n)
    (h : HasMonomialBasis (ferrersWords D) F.ideal) :
    (homEquivChartIdeal (basisChartPoint (S := S) F D h)).val = F.ideal := by
  rw [basisChartPoint, Equiv.apply_symm_apply]

/-- A chosen principal-open neighborhood on which a Ferrers word list is a basis. -/
private structure LocalFerrersData (F : AffineFamily PlaneVar R n) (p : PrimeSpectrum R) where
  D : FerrersIndex.{u} n
  r : R
  notMem : r ∉ p.asIdeal
  basis : HasMonomialBasis (ferrersWords D)
    (F.baseChange (algebraMap R (Localization.Away r))).ideal

private def localFerrersData (F : AffineFamily PlaneVar R n) (p : PrimeSpectrum R) :
    LocalFerrersData F p :=
  Classical.choice <| by
    obtain ⟨D, hD, r, hr, hb⟩ := F.exists_away_ferrers_basis p
    exact ⟨⟨⟨⟨D, hD⟩⟩, r, hr, hasMonomialBasis_ferrersWords _ hb⟩⟩

private abbrev familyCover (F : AffineFamily PlaneVar R n) : (Spec (CommRingCat.of R)).OpenCover where
  I₀ := PrimeSpectrum R
  X p := Spec (CommRingCat.of (Localization.Away (localFerrersData F p).r))
  f p := principalMap (localFerrersData F p).r
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun _ ↦ inferInstance⟩
    intro p
    use p
    have hmem : p ∈ (principalMap (localFerrersData F p).r).opensRange := by
      rw [principalMap_opensRange]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr (localFerrersData F p).notMem
    exact hmem

private def localChartPoint (F : AffineFamily PlaneVar R n) (p : PrimeSpectrum R) :
    CoordinateRing S (ferrersWords (localFerrersData F p).D) →ₐ[S]
      Localization.Away (localFerrersData F p).r :=
  basisChartPoint (F.baseChange (algebraMap R (Localization.Away (localFerrersData F p).r)))
    (localFerrersData F p).D (localFerrersData F p).basis

private theorem localChartPoint_ideal (F : AffineFamily PlaneVar R n) (p : PrimeSpectrum R) :
    (homEquivChartIdeal (localChartPoint (S := S) F p)).val =
      (F.baseChange (algebraMap R (Localization.Away (localFerrersData F p).r))).ideal :=
  basisChartPoint_ideal _ _ _

private def localGluedPoint (hn : 0 < n) (F : AffineFamily PlaneVar R n) (p : PrimeSpectrum R) :
    (familyCover F).X p ⟶ ferrersScheme S hn :=
  Spec.map (CommRingCat.ofHom (localChartPoint (S := S) F p).toRingHom) ≫
    ferrersChartInclusion S hn (localFerrersData F p).D

/-- `firstPrincipalRestriction` as a map of `S`-algebras. -/
def firstPrincipalAlgHom (r s : R) :
    Localization.Away r →ₐ[S] Localization.Away (r * s) where
  __ := firstPrincipalRestriction r s
  commutes' c := DFunLike.congr_fun (firstPrincipalRestriction_comp r s) (algebraMap S R c)

/-- `secondPrincipalRestriction` as a map of `S`-algebras. -/
def secondPrincipalAlgHom (r s : R) :
    Localization.Away s →ₐ[S] Localization.Away (r * s) where
  __ := secondPrincipalRestriction r s
  commutes' c := DFunLike.congr_fun (secondPrincipalRestriction_comp r s) (algebraMap S R c)

private theorem localGluedPoint_compatible (hn : 0 < n) (F : AffineFamily PlaneVar R n)
    (p q : PrimeSpectrum R) :
    pullback.fst ((familyCover F).f p) ((familyCover F).f q) ≫ localGluedPoint (S := S) hn F p =
    pullback.snd ((familyCover F).f p) ((familyCover F).f q) ≫ localGluedPoint (S := S) hn F q := by
  let r := (localFerrersData F p).r
  let s := (localFerrersData F q).r
  change pullback.fst (principalMap r) (principalMap s) ≫ _ =
    pullback.snd (principalMap r) (principalMap s) ≫ _
  rw [← cancel_epi (principalOverlapIso r s).hom,
    principalOverlapIso_hom_fst_assoc, principalOverlapIso_hom_snd_assoc]
  unfold localGluedPoint
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom
      ((firstPrincipalAlgHom r s).comp (localChartPoint (S := S) F p)).toRingHom) ≫
    ferrersChartInclusion S hn (localFerrersData F p).D =
    Spec.map (CommRingCat.ofHom
      ((secondPrincipalAlgHom r s).comp (localChartPoint (S := S) F q)).toRingHom) ≫
    ferrersChartInclusion S hn (localFerrersData F q).D
  apply pointInGlued_eq_of_ideal_eq
  obtain ⟨_, hp⟩ := ferrersWords_hasOne hn (localFerrersData F p).D
  obtain ⟨_, hq⟩ := ferrersWords_hasOne hn (localFerrersData F q).D
  rw [homEquivChartIdeal_comp _ _ hp, homEquivChartIdeal_comp _ _ hq,
    localChartPoint_ideal, localChartPoint_ideal]
  change ((F.baseChange (algebraMap R (Localization.Away r))).baseChange
      (firstPrincipalRestriction r s)).ideal =
    ((F.baseChange (algebraMap R (Localization.Away s))).baseChange
      (secondPrincipalRestriction r s)).ideal
  rw [F.baseChange_comp, F.baseChange_comp, firstPrincipalRestriction_comp,
    secondPrincipalRestriction_comp]

/-- The classifying morphism given by the Ferrers bases of an affine family. -/
def familyToFerrers (hn : 0 < n) (F : AffineFamily PlaneVar R n) :
    Spec (CommRingCat.of R) ⟶ ferrersScheme S hn :=
  (familyCover F).glueMorphisms (localGluedPoint (S := S) hn F)
    (localGluedPoint_compatible hn F)

theorem familyToFerrers_over_base (hn : 0 < n) (F : AffineFamily PlaneVar R n) :
    familyToFerrers (S := S) hn F ≫ ferrersToBase S hn =
      Spec.map (CommRingCat.ofHom (algebraMap S R)) := by
  apply (familyCover F).hom_ext
  intro p
  rw [familyToFerrers, Scheme.Cover.ι_glueMorphisms_assoc]
  unfold localGluedPoint
  rw [Category.assoc, chartInGlued_comp_gluedToBase]
  exact (spec_algHom_comp_algebraMap (localChartPoint (S := S) F p)).trans
    (spec_algebraMap_comp S R _).symm

/-- The classifying morphism restricts to the prescribed chart point on any
principal open on which that Ferrers word list is a basis. -/
theorem familyToFerrers_restrict (hn : 0 < n) (F : AffineFamily PlaneVar R n)
    (r : R) (D : FerrersIndex.{u} n)
    (h : HasMonomialBasis (ferrersWords D)
      (F.baseChange (algebraMap R (Localization.Away r))).ideal) :
    principalMap r ≫ familyToFerrers (S := S) hn F =
      Spec.map (CommRingCat.ofHom
        (basisChartPoint (S := S) (F.baseChange (algebraMap R (Localization.Away r))) D h).toRingHom) ≫
        ferrersChartInclusion S hn D := by
  let C := familyCover F
  let f := basisChartPoint (S := S) (F.baseChange (algebraMap R (Localization.Away r))) D h
  apply Scheme.Cover.hom_ext (C.pullback₁ (principalMap r))
  intro p
  change PrimeSpectrum R at p
  let s := (localFerrersData F p).r
  change pullback.fst (principalMap r) (principalMap s) ≫ principalMap r ≫
      familyToFerrers (S := S) hn F =
    pullback.fst (principalMap r) (principalMap s) ≫
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn D
  rw [pullback.condition_assoc]
  change pullback.snd (principalMap r) (principalMap s) ≫ (familyCover F).f p ≫
      familyToFerrers (S := S) hn F = _
  rw [familyToFerrers, Scheme.Cover.ι_glueMorphisms, ← cancel_epi (principalOverlapIso r s).hom,
    principalOverlapIso_hom_snd_assoc, principalOverlapIso_hom_fst_assoc]
  unfold localGluedPoint
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom
      ((secondPrincipalAlgHom r s).comp (localChartPoint (S := S) F p)).toRingHom) ≫
      ferrersChartInclusion S hn (localFerrersData F p).D =
    Spec.map (CommRingCat.ofHom ((firstPrincipalAlgHom r s).comp f).toRingHom) ≫
      ferrersChartInclusion S hn D
  apply pointInGlued_eq_of_ideal_eq
  obtain ⟨_, hp⟩ := ferrersWords_hasOne hn (localFerrersData F p).D
  obtain ⟨_, hD⟩ := ferrersWords_hasOne hn D
  rw [homEquivChartIdeal_comp _ _ hp, homEquivChartIdeal_comp _ _ hD,
    localChartPoint_ideal, basisChartPoint_ideal]
  change ((F.baseChange (algebraMap R (Localization.Away s))).baseChange
      (secondPrincipalRestriction r s)).ideal =
    ((F.baseChange (algebraMap R (Localization.Away r))).baseChange
      (firstPrincipalRestriction r s)).ideal
  rw [F.baseChange_comp, F.baseChange_comp, firstPrincipalRestriction_comp,
    secondPrincipalRestriction_comp]

/-- A global prescribed Ferrers basis makes the classifying morphism factor
through that chart. -/
theorem familyToFerrers_of_basis (hn : 0 < n) (F : AffineFamily PlaneVar R n)
    (D : FerrersIndex.{u} n) (h : HasMonomialBasis (ferrersWords D) F.ideal) :
    familyToFerrers (S := S) hn F =
      Spec.map (CommRingCat.ofHom (basisChartPoint (S := S) F D h).toRingHom) ≫
        ferrersChartInclusion S hn D := by
  apply (familyCover F).hom_ext
  intro p
  let r := (localFerrersData F p).r
  let a : R →ₐ[S] Localization.Away r :=
    { __ := algebraMap R (Localization.Away r)
      commutes' := fun _ ↦ rfl }
  let f := basisChartPoint (S := S) F D h
  let hLoc := F.hasMonomialBasis_baseChange a.toRingHom (ferrersWords D) h
  change principalMap r ≫ familyToFerrers hn F =
    principalMap r ≫ Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn D
  rw [familyToFerrers_restrict hn F r D hLoc, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom
      (basisChartPoint (S := S) (F.baseChange a.toRingHom) D hLoc).toRingHom) ≫
      ferrersChartInclusion S hn D =
    Spec.map (CommRingCat.ofHom (a.comp f).toRingHom) ≫ ferrersChartInclusion S hn D
  apply pointInGlued_eq_of_ideal_eq
  obtain ⟨_, hi⟩ := ferrersWords_hasOne hn D
  rw [basisChartPoint_ideal, homEquivChartIdeal_comp _ _ hi, basisChartPoint_ideal]
  rfl

variable {T : Type u} [CommRing T] [Algebra S T]

private theorem localizationAwayMap_comp (g : R →ₐ[S] T) (r : R) :
    (Localization.awayMap g.toRingHom r).comp (algebraMap R (Localization.Away r)) =
      (algebraMap T (Localization.Away (g r))).comp g.toRingHom :=
  IsLocalization.map_comp _

/-- The classifying morphism of an affine family commutes with changes of coefficients. -/
theorem familyToFerrers_natural (hn : 0 < n) (F : AffineFamily PlaneVar R n) (g : R →ₐ[S] T) :
    familyToFerrers (S := S) hn (F.baseChange g.toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ familyToFerrers (S := S) hn F := by
  let data (p : PrimeSpectrum T) := localFerrersData F (PrimeSpectrum.comap g.toRingHom p)
  let C : (Spec (CommRingCat.of T)).OpenCover :=
    { I₀ := PrimeSpectrum T
      X p := Spec (CommRingCat.of (Localization.Away (g (data p).r)))
      f p := principalMap (g (data p).r)
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨?_, fun _ ↦ inferInstance⟩
        intro p
        use p
        have hmem : p ∈ (principalMap (g (data p).r)).opensRange := by
          rw [principalMap_opensRange]
          exact (PrimeSpectrum.mem_basicOpen _ _).mpr (data p).notMem
        exact hmem }
  apply C.hom_ext
  intro p
  let r := (data p).r
  let D := (data p).D
  let Rr := Localization.Away r
  let Tr := Localization.Away (g r)
  let a : R →+* Rr := algebraMap R Rr
  let b : T →+* Tr := algebraMap T Tr
  let k := Localization.awayMapₐ g r
  have hComp : k.toRingHom.comp a = b.comp g.toRingHom := localizationAwayMap_comp g r
  have hFamily : (F.baseChange a).baseChange k.toRingHom = (F.baseChange g.toRingHom).baseChange b := by
    rw [F.baseChange_comp, F.baseChange_comp, hComp]
  have hBasis : HasMonomialBasis (ferrersWords D) (F.baseChange a).ideal := (data p).basis
  have hBaseBasis : HasMonomialBasis (ferrersWords D)
      ((F.baseChange g.toRingHom).baseChange b).ideal :=
    hFamily ▸ (F.baseChange a).hasMonomialBasis_baseChange _ _ hBasis
  change principalMap (g r) ≫ familyToFerrers (S := S) hn (F.baseChange g.toRingHom) =
    principalMap (g r) ≫ Spec.map (CommRingCat.ofHom g.toRingHom) ≫ familyToFerrers (S := S) hn F
  have hSquare : principalMap (g r) ≫ Spec.map (CommRingCat.ofHom g.toRingHom) =
      Spec.map (CommRingCat.ofHom k.toRingHom) ≫ principalMap r := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) hComp.symm
  rw [familyToFerrers_restrict hn _ _ D hBaseBasis, ← Category.assoc, hSquare, Category.assoc,
    familyToFerrers_restrict hn F r D hBasis, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom
      (basisChartPoint (S := S) ((F.baseChange g.toRingHom).baseChange b) D hBaseBasis).toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom
      (k.comp (basisChartPoint (S := S) (F.baseChange a) D hBasis)).toRingHom) ≫ _
  have hPoint :
      basisChartPoint (S := S) ((F.baseChange g.toRingHom).baseChange b) D hBaseBasis =
        k.comp (basisChartPoint (S := S) (F.baseChange a) D hBasis) := by
    apply homEquivChartIdeal.injective
    apply Subtype.ext
    obtain ⟨_, hD⟩ := ferrersWords_hasOne hn D
    rw [homEquivChartIdeal_comp _ _ hD, basisChartPoint_ideal, basisChartPoint_ideal]
    exact congrArg AffineFamily.ideal hFamily.symm
  rw [hPoint]

end QtSelection.Geometry.MonomialChart.Atlas
