import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.GlobalClosure

/-!
# Affine points of the disjoint open

The inverse image of the disjoint open under a pair of classifying maps is
the affine disjoint locus of the corresponding families.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Representable
open QuadraticChart (PlaneVar)

universe u

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] {n m : ℕ}
  (hn : 0 < n) (hm : 0 < m) (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)

/-- The morphism classifying two families over the same affine base. -/
def familyPairToFerrers : Spec (CommRingCat.of R) ⟶ inputPair S hn hm :=
  pullback.lift (familyToFerrers hn F) (familyToFerrers hm G)
    ((familyToFerrers_over_base hn F).trans (familyToFerrers_over_base hm G).symm)

@[reassoc (attr := simp)]
theorem familyPairToFerrers_fst :
    familyPairToFerrers (S := S) hn hm F G ≫ pullback.fst _ _ = familyToFerrers hn F :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem familyPairToFerrers_snd :
    familyPairToFerrers (S := S) hn hm F G ≫ pullback.snd _ _ = familyToFerrers hm G :=
  pullback.lift_snd _ _ _

private structure PrincipalPairBasis (p : PrimeSpectrum R) where
  r : R
  outside : r ∉ p.asIdeal
  D : FerrersIndex.{u} n
  E : FerrersIndex.{u} m
  left : HasMonomialBasis (ferrersWords D)
    (F.baseChange (algebraMap R (Localization.Away r))).ideal
  right : HasMonomialBasis (ferrersWords E)
    (G.baseChange (algebraMap R (Localization.Away r))).ideal

private def principalPairBasis (p : PrimeSpectrum R) : PrincipalPairBasis F G p :=
  Classical.choice <| by
    obtain ⟨D, hD, r, hr, hF⟩ := F.exists_away_ferrers_basis p
    obtain ⟨E, hE, s, hs, hG⟩ := G.exists_away_ferrers_basis p
    let D' : FerrersIndex.{u} n := ⟨⟨D, hD⟩⟩
    let E' : FerrersIndex.{u} m := ⟨⟨E, hE⟩⟩
    refine ⟨⟨r * s, fun h ↦ (p.isPrime.mem_or_mem h).elim hr hs, D', E', ?_, ?_⟩⟩
    · have h := (F.baseChange (algebraMap R (Localization.Away r))).hasMonomialBasis_baseChange
        (firstPrincipalRestriction r s) (ferrersWords D') (hasMonomialBasis_ferrersWords D' hF)
      rwa [F.baseChange_comp, firstPrincipalRestriction_comp] at h
    · have h := (G.baseChange (algebraMap R (Localization.Away s))).hasMonomialBasis_baseChange
        (secondPrincipalRestriction r s) (ferrersWords E') (hasMonomialBasis_ferrersWords E' hG)
      rwa [G.baseChange_comp, secondPrincipalRestriction_comp] at h

private abbrev principalPairCover : (Spec (CommRingCat.of R)).OpenCover where
  I₀ := PrimeSpectrum R
  X p := Spec (CommRingCat.of (Localization.Away (principalPairBasis F G p).r))
  f p := principalMap (principalPairBasis F G p).r
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun _ ↦ inferInstance⟩
    intro p
    refine ⟨p, ?_⟩
    have hp : p ∈ (principalMap (principalPairBasis F G p).r).opensRange := by
      rw [principalMap_opensRange]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr (principalPairBasis F G p).outside
    exact hp

private def pairChartPoint (p : PrimeSpectrum R) :
    PairRing S (principalPairBasis F G p).D (principalPairBasis F G p).E →ₐ[S]
      Localization.Away (principalPairBasis F G p).r :=
  let B := principalPairBasis F G p
  let f := basisChartPoint (S := S) (F.baseChange (algebraMap R (Localization.Away B.r))) B.D B.left
  let g := basisChartPoint (S := S) (G.baseChange (algebraMap R (Localization.Away B.r))) B.E B.right
  Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)

private theorem pairChartPoint_factor (p : PrimeSpectrum R) :
    Spec.map (CommRingCat.ofHom (pairChartPoint (S := S) F G p).toRingHom) ≫
      chartPairInclusion S (principalPairBasis F G p).D (principalPairBasis F G p).E hn hm =
    principalMap (principalPairBasis F G p).r ≫ familyPairToFerrers (S := S) hn hm F G := by
  let B := principalPairBasis F G p
  let f := basisChartPoint (S := S) (F.baseChange (algebraMap R (Localization.Away B.r))) B.D B.left
  let g := basisChartPoint (S := S) (G.baseChange (algebraMap R (Localization.Away B.r))) B.E B.right
  apply pullback.hom_ext
  · rw [Category.assoc, chartPairInclusion_fst, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, Category.assoc, familyPairToFerrers_fst,
      familyToFerrers_restrict hn F B.r B.D B.left]
    exact congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k) ≫ ferrersChartInclusion S hn B.D)
      (congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeLeft f g (fun _ _ ↦ Commute.all _ _)))
  · rw [Category.assoc, chartPairInclusion_snd, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, Category.assoc, familyPairToFerrers_snd,
      familyToFerrers_restrict hm G B.r B.E B.right]
    exact congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k) ≫ ferrersChartInclusion S hm B.E)
      (congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeRight' f g (fun _ _ ↦ Commute.all _ _)))

include hn hm in
private theorem pairChartPoint_baseChange (p : PrimeSpectrum R) :
    let B := principalPairBasis F G p
    let a := (pairChartPoint (S := S) F G p).toRingHom
    (firstPairFamily S B.D B.E).baseChange a = F.baseChange (algebraMap R (Localization.Away B.r)) ∧
    (secondPairFamily S B.D B.E).baseChange a = G.baseChange (algebraMap R (Localization.Away B.r)) := by
  let B := principalPairBasis F G p
  let a := pairChartPoint (S := S) F G p
  let b := IsScalarTower.toAlgHom S R (Localization.Away B.r)
  have h := pairChartPoint_factor (S := S) hn hm F G p
  change (firstPairFamily S B.D B.E).baseChange a.toRingHom = F.baseChange b.toRingHom ∧
    (secondPairFamily S B.D B.E).baseChange a.toRingHom = G.baseChange b.toRingHom
  constructor
  · apply familyToFerrers_injective (S := S) hn
    rw [familyToFerrers_natural hn (firstPairFamily S B.D B.E) a,
      firstPairFamily_toFerrers S _ _ hn hm, ← Category.assoc, h,
      Category.assoc, familyPairToFerrers_fst, familyToFerrers_natural hn F b]
    rfl
  · apply familyToFerrers_injective (S := S) hm
    rw [familyToFerrers_natural hm (secondPairFamily S B.D B.E) a,
      secondPairFamily_toFerrers S _ _ hn hm, ← Category.assoc, h,
      Category.assoc, familyPairToFerrers_snd, familyToFerrers_natural hm G b]
    rfl

/-- The global open of disjoint pairs pulls back to the disjoint locus of the families. -/
theorem familyPairToFerrers_preimage_disjointPairOpen :
    familyPairToFerrers (S := S) hn hm F G ⁻¹ᵁ disjointPairOpen S hn hm = F.disjointOpen G := by
  apply Opens.ext
  ext p
  obtain ⟨j, q, rfl⟩ := (principalPairCover F G).exists_eq p
  let B := principalPairBasis F G j
  let a := pairChartPoint (S := S) F G j
  let k : Spec (CommRingCat.of (Localization.Away B.r)) ⟶ Spec (CommRingCat.of (PairRing S B.D B.E)) :=
    Spec.map (CommRingCat.ofHom a.toRingHom)
  let c := chartPairInclusion S B.D B.E hn hm
  change PrimeSpectrum (Localization.Away B.r) at q
  have hFactor : k ≫ c = principalMap B.r ≫ familyPairToFerrers (S := S) hn hm F G :=
    pairChartPoint_factor hn hm F G j
  have hFamilies := pairChartPoint_baseChange (S := S) hn hm F G j
  change ((principalMap B.r ≫ familyPairToFerrers (S := S) hn hm F G) q ∈
    disjointPairOpen S hn hm) ↔ principalMap B.r q ∈ F.disjointOpen G
  rw [← hFactor]
  change k q ∈ (c ⁻¹ᵁ disjointPairOpen S hn hm) ↔ principalMap B.r q ∈ F.disjointOpen G
  rw [disjointPairOpen_preimage S hn hm (B.D, B.E)]
  change q ∈ (PrimeSpectrum.comap a.toRingHom) ⁻¹'
      disjointLocus (firstPairFamily S B.D B.E) (secondPairFamily S B.D B.E) ↔
    q ∈ (PrimeSpectrum.comap (algebraMap R (Localization.Away B.r))) ⁻¹' disjointLocus F G
  have e := disjointLocus_baseChange a.toRingHom (firstPairFamily S B.D B.E) (secondPairFamily S B.D B.E)
  rw [← e, ← disjointLocus_baseChange (algebraMap R (Localization.Away B.r)) F G,
    hFamilies.1, hFamilies.2]

/-- A comaximal pair of affine families gives a point of the global disjoint open. -/
def familyPairToDisjointOpen (hc : IsCoprime F.ideal G.ideal) :
    Spec (CommRingCat.of R) ⟶ disjointPairOpen S hn hm :=
  IsOpenImmersion.lift (disjointPairOpen S hn hm).ι (familyPairToFerrers (S := S) hn hm F G) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    change p ∈ familyPairToFerrers (S := S) hn hm F G ⁻¹ᵁ disjointPairOpen S hn hm
    rw [familyPairToFerrers_preimage_disjointPairOpen]
    exact (isCoprime_iff_forall_mem_disjointLocus F G).mp hc p)

@[reassoc (attr := simp)]
theorem familyPairToDisjointOpen_comp (hc : IsCoprime F.ideal G.ideal) :
    familyPairToDisjointOpen (S := S) hn hm F G hc ≫ (disjointPairOpen S hn hm).ι =
      familyPairToFerrers hn hm F G :=
  IsOpenImmersion.lift_fac _ _ _

private theorem unionToFerrers_eq_of_coprime (hc : IsCoprime F.ideal G.ideal) (h : 0 < n + m) :
    unionToFerrers (S := S) F G h =
      (F.disjointOpen G).ι ≫ familyToFerrers (S := S) h (F.disjointUnion G hc) := by
  let r : DisjointBasic F G := ⟨1, fun p _ ↦ (isCoprime_iff_forall_mem_disjointLocus F G).mp hc p⟩
  let _ : IsIso (F.disjointOpen G).ι := disjointOpen_isIso_of_coprime F G hc
  have : IsIso (disjointPrincipal F G r ≫ (F.disjointOpen G).ι) := by
    rw [disjointPrincipal_comp]
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [principalMap_opensRange]
    exact PrimeSpectrum.basicOpen_one
  let _ : IsIso (disjointPrincipal F G r) := IsIso.of_isIso_comp_right _ (F.disjointOpen G).ι
  rw [← cancel_epi (disjointPrincipal F G r), unionToFerrers_restrict, disjointPrincipal_comp_assoc]
  change familyToFerrers (S := S) h (unionOnBasic F G r) =
    Spec.map (CommRingCat.ofHom (IsScalarTower.toAlgHom S R (Localization.Away r.val)).toRingHom) ≫
      familyToFerrers (S := S) h (F.disjointUnion G hc)
  rw [← familyToFerrers_natural h _ (IsScalarTower.toAlgHom S R (Localization.Away r.val))]
  apply congrArg (familyToFerrers h)
  rw [unionOnBasic, baseChange_disjointUnion]
  rfl

/-- The global union of an affine disjoint pair classifies its union ideal. -/
@[reassoc]
theorem familyPairToDisjointOpen_comp_globalUnionToFerrers
    (hc : IsCoprime F.ideal G.ideal) (h : 0 < n + m) :
    familyPairToDisjointOpen (S := S) hn hm F G hc ≫ globalUnionToFerrers S hn hm h =
      familyToFerrers (S := S) h (F.disjointUnion G hc) := by
  apply (principalPairCover F G).hom_ext
  intro p
  change PrimeSpectrum R at p
  let B := principalPairBasis F G p
  let a := pairChartPoint (S := S) F G p
  let FChart := firstPairFamily S B.D B.E
  let GChart := secondPairFamily S B.D B.E
  let FLocal := FChart.baseChange a.toRingHom
  let GLocal := GChart.baseChange a.toRingHom
  have hFamilies : FLocal = F.baseChange (algebraMap R (Localization.Away B.r)) ∧
      GLocal = G.baseChange (algebraMap R (Localization.Away B.r)) :=
    pairChartPoint_baseChange (S := S) hn hm F G p
  have hcLocal : IsCoprime FLocal.ideal GLocal.ideal := by
    rw [hFamilies.1, hFamilies.2]
    exact baseChange_coprime _ hc
  let U := FLocal.disjointOpen GLocal
  let _ : IsIso U.ι := disjointOpen_isIso_of_coprime FLocal GLocal hcLocal
  let chartLift := disjointOpenMap FChart GChart a ≫ disjointPairChartInclusion S hn hm (B.D, B.E)
  have hlift : U.ι ≫ principalMap B.r ≫ familyPairToDisjointOpen (S := S) hn hm F G hc =
      chartLift := by
    rw [← cancel_mono (disjointPairOpen S hn hm).ι]
    simp only [chartLift, Category.assoc, familyPairToDisjointOpen_comp,
      disjointPairChartInclusion_comp]
    change _ = disjointOpenMap FChart GChart a ≫ (FChart.disjointOpen GChart).ι ≫
      chartPairInclusion S B.D B.E hn hm
    rw [disjointOpenMap_comp_assoc]
    exact congrArg (fun f ↦ U.ι ≫ f) (pairChartPoint_factor (S := S) hn hm F G p).symm
  change principalMap B.r ≫ _ = principalMap B.r ≫ _
  rw [← cancel_epi U.ι]
  have hUnion := congrArg (· ≫ globalUnionToFerrers S hn hm h) hlift
  simp only [Category.assoc] at hUnion
  rw [hUnion]
  change (disjointOpenMap FChart GChart a ≫ disjointPairChartInclusion S hn hm (B.D, B.E)) ≫
    globalUnionToFerrers S hn hm h = _
  rw [Category.assoc, globalUnionToFerrers_restrict,
    ← unionToFerrers_natural FChart GChart a, unionToFerrers_eq_of_coprime FLocal GLocal hcLocal]
  change U.ι ≫ familyToFerrers (S := S) h (FLocal.disjointUnion GLocal hcLocal) =
    U.ι ≫ Spec.map (CommRingCat.ofHom (IsScalarTower.toAlgHom S R (Localization.Away B.r)).toRingHom) ≫
      familyToFerrers (S := S) h (F.disjointUnion G hc)
  rw [← familyToFerrers_natural h _ (IsScalarTower.toAlgHom S R (Localization.Away B.r))]
  apply congrArg (fun X ↦ U.ι ≫ familyToFerrers (S := S) h X)
  apply AffineFamily.ext
  rw [baseChange_disjointUnion, disjointUnion_ideal, disjointUnion_ideal, hFamilies.1, hFamilies.2]
  rfl

/-- Every affine point of the global disjoint open is classified by a comaximal pair. -/
theorem exists_familyPairToDisjointOpen_eq
    (a : Spec (CommRingCat.of R) ⟶ disjointPairOpen S hn hm)
    (ha : a ≫ (disjointPairOpen S hn hm).ι ≫ inputPairToBase S hn hm = Spec.algebraMap S R) :
    ∃ (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m) (hc : IsCoprime F.ideal G.ideal),
      familyPairToDisjointOpen (S := S) hn hm F G hc = a := by
  let b := a ≫ (disjointPairOpen S hn hm).ι
  have hBase₁ : (b ≫ pullback.fst _ _) ≫ ferrersToBase S hn = Spec.algebraMap S R := by
    simpa only [b, Category.assoc] using ha
  have hBase₂ : (b ≫ pullback.snd _ _) ≫ ferrersToBase S hm = Spec.algebraMap S R := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hBase₁]
  obtain ⟨F, hF⟩ := exists_familyToFerrers_eq hn _ hBase₁
  obtain ⟨G, hG⟩ := exists_familyToFerrers_eq hm _ hBase₂
  have hb : familyPairToFerrers (S := S) hn hm F G = b := by
    apply pullback.hom_ext
    · rw [familyPairToFerrers_fst, hF]
    · rw [familyPairToFerrers_snd, hG]
  have hc : IsCoprime F.ideal G.ideal := by
    apply (isCoprime_iff_forall_mem_disjointLocus F G).mpr
    intro p
    change p ∈ F.disjointOpen G
    rw [← familyPairToFerrers_preimage_disjointPairOpen (S := S) hn hm F G, hb]
    exact (a p).property
  refine ⟨F, G, hc, ?_⟩
  rw [← cancel_mono (disjointPairOpen S hn hm).ι, familyPairToDisjointOpen_comp, hb]

end QtSelection.Geometry.MonomialChart.Atlas
