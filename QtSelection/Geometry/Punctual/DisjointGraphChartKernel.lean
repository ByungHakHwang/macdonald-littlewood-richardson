import QtSelection.Geometry.Punctual.DisjointGraphChart

/-!
# The actual graph ideal on the disjoint affine chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily QuadraticChart Representable

universe u


private theorem isClosedImmersion_pullback_snd_comp_mono {X Y Z W : Scheme.{u}}
    (f : X ⟶ W) (g : Y ⟶ W) (i : W ⟶ Z) [IsClosedImmersion f] [Mono i] :
    IsClosedImmersion (pullback.snd (f ≫ i) (g ≫ i)) := by
  let hc := pullbackIsPullbackOfCompMono f g i
  let e := limit.isoLimitCone ⟨_, hc⟩
  have hs : e.inv ≫ pullback.snd (f ≫ i) (g ≫ i) = pullback.snd f g :=
    limit.isoLimitCone_inv_π ⟨_, hc⟩ WalkingCospan.right
  rw [← e.hom_inv_id_assoc (pullback.snd (f ≫ i) (g ≫ i)), hs]
  infer_instance

private theorem quotientSpec_factors_iff_le {R : Type u} [CommRing R] (I J : Ideal R) :
    (∃ a : Spec (CommRingCat.of (R ⧸ J)) ⟶ Spec (CommRingCat.of (R ⧸ I)),
      a ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) ↔ I ≤ J := by
  constructor
  · rintro ⟨a, ha⟩ r hr
    rw [← Spec.map_preimage a, ← Spec.map_comp] at ha
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective ha)) r
    change (Spec.preimage a).hom (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r at h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← h]
    change (Spec.preimage a).hom (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  · intro h
    refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h)), ?_⟩
    rw [← Spec.map_comp]
    rfl

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] {n m : ℕ}
variable {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
variable (g : CoordinateRing S (ferrersWords E) →ₐ[S] R)
variable (H : AffineFamily PlaneVar R (n + m))

local notation "F" => (chartAffineFamily f (by simp) : AffineFamily PlaneVar R n)
local notation "G" => (chartAffineFamily g (by simp) : AffineFamily PlaneVar R m)
local notation "c" => familyTriplePoint (S := S) hn hm h F G H
local notation "graph" => globalUnionGraphMap S hn hm h
local notation "J" => AffineFamily.containmentIdeal F H ⊔ AffineFamily.containmentIdeal G H
local notation "j" => Scheme.Opens.ι (disjointPairOpen S hn hm)
local notation "p" => pullback.snd graph c

/-- Pulling the actual graph back to an affine base with disjoint inputs is a closed immersion. -/
theorem disjointUnionGraphChart_isClosedImmersion (hc : IsCoprime (F).ideal (G).ideal) :
    IsClosedImmersion p := by
  let hF : HasMonomialBasis (ferrersWords D) (F).ideal := (homEquivChartIdeal f).property
  let hG : HasMonomialBasis (ferrersWords E) (G).ideal := (homEquivChartIdeal g).property
  obtain ⟨v, hv⟩ := exists_familyTriplePoint_factor_disjointUnion (S := S) hn hm h F G D E hF hG hc
  have hInput : v ≫ j = familyInputPair (S := S) hn hm F G := by
    simpa only [Category.assoc, globalUnionGraphMap_fst, familyTriplePoint_fst] using
      congrArg (· ≫ pullback.fst _ _) hv
  let s := inputPairToBase S hn hm
  let t := ferrersToBase S h
  let u := globalUnionToFerrers S hn hm h
  let d := graphDomainMap j s t
  let hGraph := (globalUnionToFerrers_over_base S hn hm h).symm
  let k := pullback.lift (𝟙 _) u (show 𝟙 _ ≫ (j ≫ s) = u ≫ t by simpa using hGraph)
  have hBase : v ≫ (j ≫ s) = familyToFerrers (S := S) h H ≫ t := by
    rw [← Category.assoc, hInput]
    change familyInputPair (S := S) hn hm F G ≫ pullback.fst _ _ ≫ ferrersToBase S hn =
      familyToFerrers (S := S) h H ≫ ferrersToBase S h
    rw [familyInputPair_fst_assoc, familyToFerrers_over_base, familyToFerrers_over_base]
  let a := pullback.lift v (familyToFerrers (S := S) h H) hBase
  have ha : a ≫ d = c := by
    apply pullback.hom_ext
    · rw [Category.assoc, graphDomainMap_fst, pullback.lift_fst_assoc, hInput, familyTriplePoint_fst]
    · rw [Category.assoc, graphDomainMap_snd, pullback.lift_snd, familyTriplePoint_snd]
  have hk : k ≫ d = graph := graphOnDomain_comp_graphDomainMap j s t u hGraph
  let : (ferrersScheme S h).IsSeparated := ⟨by
    rw [← terminal.comp_from (ferrersToBase S h)]
    infer_instance⟩
  let : IsClosedImmersion k := relativeGraph_isClosedImmersion (j ≫ s) t u hGraph
  let : IsClosedImmersion (pullback.snd (k ≫ d) (a ≫ d)) :=
    isClosedImmersion_pullback_snd_comp_mono k a d
  let e := pullback.congrHom hk ha
  have he : e.inv ≫ pullback.snd (k ≫ d) (a ≫ d) = p := by
    rw [pullback.congrHom_inv, pullback.lift_snd, Category.comp_id]
  rw [← he]
  infer_instance

/-- The actual graph pullback is the quotient by the two containment ideals,
with precisely its original scheme immersion into the affine chart. -/
theorem disjointUnionGraphChart_exists_specIso (hc : IsCoprime (F).ideal (G).ideal) :
    ∃ e : pullback graph c ≅ Spec (CommRingCat.of (R ⧸ J)),
      p = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp (disjointUnionGraphChart_isClosedImmersion hn hm h f g H hc)
  have hFactor (T : Ideal R) : I ≤ T ↔
      ∃ z : Spec (CommRingCat.of (R ⧸ T)) ⟶ (disjointPairOpen S hn hm : Scheme),
        z ≫ graph = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk T)) ≫ c := by
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk T))
    constructor
    · intro hi
      obtain ⟨a, ha⟩ := (quotientSpec_factors_iff_le I T).mpr hi
      refine ⟨a ≫ e.inv ≫ pullback.fst graph c, ?_⟩
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e.inv,
        he, Iso.inv_hom_id_assoc, ← Category.assoc a, ha]
    · rintro ⟨z, hz⟩
      let a := pullback.lift z q hz
      apply (quotientSpec_factors_iff_le I T).mp
      refine ⟨a ≫ e.hom, ?_⟩
      rw [Category.assoc, ← he, pullback.lift_snd]
  have hLe (T : Ideal R) : I ≤ T ↔ J ≤ T :=
    (hFactor T).trans (disjointUnionGraph_factor_iff_containmentIdeal_le hn hm h f g H hc T)
  have hij : I = J := le_antisymm ((hLe J).mpr le_rfl) ((hLe I).mp le_rfl)
  subst I
  exact ⟨e, he⟩

/-- On an affine open chart already in the disjoint locus, the global graph's
actual kernel sheaf restricts to the ideal of the two containment equations. -/
theorem disjointUnionGraphMap_ker_comap_eq_quotient (hc : IsCoprime (F).ideal (G).ideal)
    [IsOpenImmersion c] [IsNoetherianRing S] :
    (graph).ker.comap c = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker := by
  obtain ⟨e, he⟩ := disjointUnionGraphChart_exists_specIso hn hm h f g H hc
  rw [← ker_pullback_snd_eq_comap c graph, he, Scheme.Hom.ker_comp_of_isIso]

private theorem ker_spec_quotient_eq_ofIdealTop {R : Type u} [CommRing R] (I : Ideal R) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker =
      Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let a := Scheme.ΓSpecIso (CommRingCat.of R)
  let b := Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))
  rw [Scheme.ker_of_isAffine]
  apply congrArg Scheme.IdealSheafData.ofIdealTop
  calc
    _ = RingHom.ker (((Spec.map q).appTop ≫ b.hom).hom) :=
      (RingHom.ker_equiv_comp _ b.commRingCatIsoToRingEquiv).symm
    _ = RingHom.ker ((a.hom ≫ q).hom) :=
      congrArg (RingHom.ker ∘ CommRingCat.Hom.hom) (Scheme.ΓSpecIso_naturality q)
    _ = I.comap a.hom.hom := by
      rw [CommRingCat.hom_comp, ← RingHom.comap_ker]
      change (RingHom.ker (Ideal.Quotient.mk I)).comap a.hom.hom = I.comap a.hom.hom
      rw [Ideal.mk_ker]
    _ = _ := Ideal.comap_symm a.symm.commRingCatIsoToRingEquiv

/-- The actual graph kernel on the affine disjoint chart is the ideal sheaf
associated to the two containment ideals in the chart's coefficient ring. -/
theorem disjointUnionGraphMap_ker_comap_eq_ofIdealTop (hc : IsCoprime (F).ideal (G).ideal)
    [IsOpenImmersion c] [IsNoetherianRing S] :
    (graph).ker.comap c =
      Scheme.IdealSheafData.ofIdealTop ((J).map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) :=
  (disjointUnionGraphMap_ker_comap_eq_quotient hn hm h f g H hc).trans
    (ker_spec_quotient_eq_ofIdealTop J)

end QtSelection.Geometry.MonomialChart.Atlas
