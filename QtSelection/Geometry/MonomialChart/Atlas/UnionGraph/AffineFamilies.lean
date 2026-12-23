import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.GlobalClosure

/-!
# Affine families on the global union graph

A triple of embedded finite plane families gives a morphism to the ambient
product. A coprime pair with Ferrers bases gives a point of the actual
disjoint-union graph. Schematic dominance then extends such a factorization
from an open of the parameter scheme to the graph closure.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Representable
open QuadraticChart (PlaneVar)

universe u

variable {S R T : Type u} [CommRing S] [CommRing R] [CommRing T]
  [Algebra S R] [Algebra S T] {n m : ℕ}

/-- The two input families give a point of the relative product. -/
def familyInputPair (hn : 0 < n) (hm : 0 < m)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m) :
    Spec (CommRingCat.of R) ⟶ inputPair S hn hm :=
  pullback.lift (familyToFerrers (S := S) hn F) (familyToFerrers hm G)
    ((familyToFerrers_over_base hn F).trans (familyToFerrers_over_base hm G).symm)

@[reassoc (attr := simp)]
theorem familyInputPair_fst (hn : 0 < n) (hm : 0 < m)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m) :
    familyInputPair (S := S) hn hm F G ≫ pullback.fst _ _ = familyToFerrers hn F :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem familyInputPair_snd (hn : 0 < n) (hm : 0 < m)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m) :
    familyInputPair (S := S) hn hm F G ≫ pullback.snd _ _ = familyToFerrers hm G :=
  pullback.lift_snd _ _ _

/-- The three embedded families give an affine point of the graph ambient. -/
def familyTriplePoint (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R (n + m)) :
    Spec (CommRingCat.of R) ⟶ unionGraphAmbient S hn hm h :=
  pullback.lift (familyInputPair (S := S) hn hm F G) (familyToFerrers (S := S) h H) (by
    change familyInputPair hn hm F G ≫ pullback.fst _ _ ≫ ferrersToBase S hn = _
    rw [familyInputPair_fst_assoc, familyToFerrers_over_base, familyToFerrers_over_base])

@[reassoc (attr := simp)]
theorem familyTriplePoint_fst (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R (n + m)) :
    familyTriplePoint (S := S) hn hm h F G H ≫ pullback.fst _ _ = familyInputPair hn hm F G :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem familyTriplePoint_snd (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R (n + m)) :
    familyTriplePoint (S := S) hn hm h F G H ≫ pullback.snd _ _ = familyToFerrers h H :=
  pullback.lift_snd _ _ _

/-- The ambient point construction commutes with change of coefficient ring. -/
theorem familyTriplePoint_natural (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R (n + m)) (a : R →ₐ[S] T) :
    familyTriplePoint (S := S) hn hm h
        (F.baseChange a.toRingHom) (G.baseChange a.toRingHom) (H.baseChange a.toRingHom) =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ familyTriplePoint (S := S) hn hm h F G H := by
  apply pullback.hom_ext
  · simp only [Category.assoc, familyTriplePoint_fst]
    apply pullback.hom_ext
    · simp only [Category.assoc, familyInputPair_fst, familyToFerrers_natural]
    · simp only [Category.assoc, familyInputPair_snd, familyToFerrers_natural]
  · simp only [Category.assoc, familyTriplePoint_snd, familyToFerrers_natural]

private theorem chartPairFst_eq {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m}
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
    (g : CoordinateRing S (ferrersWords E) →ₐ[S] R)
    (hn : 0 < n) (hm : 0 < m) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.productMap f g).toRingHom) ≫
      chartPairInclusion S D E hn hm ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn D := by
  rw [chartPairInclusion_fst, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a) ≫ ferrersChartInclusion S hn D)
  apply RingHom.ext
  intro x
  exact Algebra.TensorProduct.productMap_left_apply f g x

private theorem chartPairSnd_eq {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m}
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
    (g : CoordinateRing S (ferrersWords E) →ₐ[S] R)
    (hn : 0 < n) (hm : 0 < m) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.productMap f g).toRingHom) ≫
      chartPairInclusion S D E hn hm ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ ferrersChartInclusion S hm E := by
  rw [chartPairInclusion_snd, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a) ≫ ferrersChartInclusion S hm E)
  apply RingHom.ext
  intro x
  exact Algebra.TensorProduct.productMap_right_apply f g x

set_option maxHeartbeats 1000000 in
private theorem unionToFerrers_of_coprime_affine (h : 0 < n + m)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (hc : IsCoprime F.ideal G.ideal) :
    unionToFerrers (S := S) F G h =
      (disjointOpen F G).ι ≫ familyToFerrers (S := S) h (F.disjointUnion G hc) := by
  apply (disjointPrincipalCover F G).hom_ext
  intro r
  change DisjointBasic F G at r
  rw [unionToFerrers_restrict, disjointPrincipal_comp_assoc]
  let a : R →ₐ[S] Localization.Away r.val := IsScalarTower.toAlgHom S R _
  change familyToFerrers (S := S) h (unionOnBasic F G r) =
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ familyToFerrers h (F.disjointUnion G hc)
  rw [← familyToFerrers_natural h _ a, baseChange_disjointUnion]
  rfl

/-- A coprime pair and its union give an affine point of the actual disjoint
union graph when the inputs are expressed on Ferrers charts. -/
theorem exists_familyTriplePoint_factor_disjointUnion (hn : 0 < n) (hm : 0 < m)
    (h : 0 < n + m) (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
    (hF : HasMonomialBasis (ferrersWords D) F.ideal)
    (hG : HasMonomialBasis (ferrersWords E) G.ideal)
    (hc : IsCoprime F.ideal G.ideal) :
    ∃ q : Spec (CommRingCat.of R) ⟶ (disjointPairOpen S hn hm : Scheme),
      q ≫ globalUnionGraphMap S hn hm h =
        familyTriplePoint (S := S) hn hm h F G (F.disjointUnion G hc) := by
  let f := basisChartPoint (S := S) F D hF
  let g := basisChartPoint (S := S) G E hG
  let a := Algebra.TensorProduct.productMap f g
  let A := Spec.map (CommRingCat.ofHom (R := PairRing S D E) (S := R) a.toRingHom)
  let P := chartPairInclusion S D E hn hm
  have hpF : A ≫ P ≫ pullback.fst _ _ = familyToFerrers (S := S) hn F :=
    (chartPairFst_eq f g hn hm).trans (familyToFerrers_of_basis hn F D hF).symm
  have hpG : A ≫ P ≫ pullback.snd _ _ = familyToFerrers (S := S) hm G :=
    (chartPairSnd_eq f g hn hm).trans (familyToFerrers_of_basis hm G E hG).symm
  let F₀ := firstPairFamily S D E
  let G₀ := secondPairFamily S D E
  let F' := F₀.baseChange a.toRingHom
  let G' := G₀.baseChange a.toRingHom
  have hF' : F' = F := by
    apply familyToFerrers_injective (S := S) hn
    rw [familyToFerrers_natural, firstPairFamily_toFerrers S D E hn hm]
    exact hpF
  have hG' : G' = G := by
    apply familyToFerrers_injective (S := S) hm
    rw [familyToFerrers_natural, secondPairFamily_toFerrers S D E hn hm]
    exact hpG
  have hc' : IsCoprime F'.ideal G'.ideal := by rw [hF', hG']; exact hc
  let j := (disjointOpen F' G').ι
  let _ : IsIso j := disjointOpen_isIso_of_coprime F' G' hc'
  let v := inv j ≫ disjointOpenMap F₀ G₀ a
  have hv : v ≫ (chartPairDisjoint S D E).ι = A := by
    change (inv j ≫ disjointOpenMap F₀ G₀ a) ≫ (disjointOpen F₀ G₀).ι = A
    rw [Category.assoc, disjointOpenMap_comp]
    change inv j ≫ j ≫ A = A
    exact IsIso.inv_hom_id_assoc _ _
  have hvOut : v ≫ unionToFerrers (S := S) F₀ G₀ h =
      familyToFerrers (S := S) h (F.disjointUnion G hc) := by
    change (inv j ≫ disjointOpenMap F₀ G₀ a) ≫ unionToFerrers (S := S) F₀ G₀ h = _
    rw [Category.assoc, ← unionToFerrers_natural F₀ G₀ a, unionToFerrers_of_coprime_affine h F' G' hc']
    change inv j ≫ j ≫ familyToFerrers h (F'.disjointUnion G' hc') = _
    rw [IsIso.inv_hom_id_assoc]
    congr 1
    apply AffineFamily.ext
    rw [disjointUnion_ideal, disjointUnion_ideal, hF', hG']
  let q := v ≫ disjointPairChartInclusion S hn hm (D, E)
  refine ⟨q, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, globalUnionGraphMap_fst, familyTriplePoint_fst]
    change (v ≫ disjointPairChartInclusion S hn hm (D, E)) ≫ (disjointPairOpen S hn hm).ι =
      familyInputPair hn hm F G
    rw [Category.assoc, disjointPairChartInclusion_comp, ← Category.assoc v, hv]
    apply pullback.hom_ext
    · simpa only [Category.assoc, familyInputPair_fst] using hpF
    · simpa only [Category.assoc, familyInputPair_snd] using hpG
  · simp only [q, Category.assoc, globalUnionGraphMap_snd, familyTriplePoint_snd,
      globalUnionToFerrers_restrict]
    exact hvOut

/-- The principal open of a nonzero element of a domain is schematically dense. -/
theorem principalMap_isSchemeTheoreticallyDominant {A : Type u} [CommRing A] [IsDomain A]
    {r : A} (hr : r ≠ 0) : IsSchemeTheoreticallyDominant (principalMap r) := by
  have hd : IsDominant (principalMap r) := by
    constructor
    change Dense (Set.range (principalMap r))
    rw [← Scheme.Hom.coe_opensRange, principalMap_opensRange]
    have hmem : (⊥ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen r := by
      rw [PrimeSpectrum.mem_basicOpen]
      change r ∉ (⊥ : Ideal A)
      simpa only [Ideal.mem_bot] using hr
    exact (PrimeSpectrum.basicOpen r).isOpen.dense ⟨_, hmem⟩
  exact IsSchemeTheoreticallyDominant.of_isDominant _

/-- A morphism whose restriction along a schematically dominant map factors
through the disjoint union graph itself factors through its schematic closure. -/
theorem exists_factor_globalUnionGraphClosure_of_dominant (hn : 0 < n) (hm : 0 < m)
    (h : 0 < n + m) {Y U : Scheme.{u}} (j : U ⟶ Y) [IsSchemeTheoreticallyDominant j]
    (p : Y ⟶ unionGraphAmbient S hn hm h) (q : U ⟶ (disjointPairOpen S hn hm : Scheme))
    (hq : q ≫ globalUnionGraphMap S hn hm h = j ≫ p) :
    ∃ a : Y ⟶ globalUnionGraphClosure S hn hm h,
      a ≫ (globalUnionGraphMap S hn hm h).imageι = p := by
  let f := globalUnionGraphMap S hn hm h
  have hker : f.ker ≤ p.ker := calc
    f.ker ≤ (q ≫ f).ker := q.le_ker_comp f
    _ = (j ≫ p).ker := congrArg Scheme.Hom.ker hq
    _ = p.ker := by rw [Scheme.Hom.ker_comp, j.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  refine ⟨p.toImage ≫ Scheme.IdealSheafData.inclusion hker, ?_⟩
  change (p.toImage ≫ Scheme.IdealSheafData.inclusion hker) ≫ f.imageι = p
  rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]

end QtSelection.Geometry.MonomialChart.Atlas
