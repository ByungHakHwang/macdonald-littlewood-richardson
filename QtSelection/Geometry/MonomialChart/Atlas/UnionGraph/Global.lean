import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.Cover
import QtSelection.Geometry.MonomialChart.Atlas.AffineRepresentability
import QtSelection.Geometry.AffineUnionGraph.Naturality

/-!
# The global disjoint-union morphism

Over each product of two Ferrers charts, the two universal families determine
an open disjoint locus and a union morphism. Agreement on overlaps follows from
affine representability and coefficient-change compatibility.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable
open AffineFamily
open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

private abbrev PairIndex := FerrersIndex.{u} n × FerrersIndex.{u} m

local notation "ProductScheme" => pullback (ferrersToBase S hn) (ferrersToBase S hm)

private abbrev pairSpec (i : PairIndex (n := n) (m := m)) :=
  Spec (CommRingCat.of (PairRing S i.1 i.2))

private abbrev intoProduct (i : PairIndex (n := n) (m := m)) : pairSpec S i ⟶ ProductScheme :=
  chartPairInclusion S i.1 i.2 hn hm

local instance intoProduct_isOpenImmersion (i : PairIndex (n := n) (m := m)) :
    IsOpenImmersion (intoProduct S hn hm i) := by
  change IsOpenImmersion ((chartPairOpenCover S hn hm).f i)
  exact (chartPairOpenCover S hn hm).map_prop i

variable {T : Type u} [CommRing T]

private theorem pairFamilies_agree [Algebra S T]
    (i j : PairIndex (n := n) (m := m))
    (a : PairRing S i.1 i.2 →ₐ[S] T) (b : PairRing S j.1 j.2 →ₐ[S] T)
    (h : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ intoProduct S hn hm i =
      Spec.map (CommRingCat.ofHom b.toRingHom) ≫ intoProduct S hn hm j) :
    (firstPairFamily S i.1 i.2).baseChange a.toRingHom =
      (firstPairFamily S j.1 j.2).baseChange b.toRingHom ∧
    (secondPairFamily S i.1 i.2).baseChange a.toRingHom =
      (secondPairFamily S j.1 j.2).baseChange b.toRingHom := by
  constructor
  · apply familyToFerrers_injective (S := S) hn
    simp only [familyToFerrers_natural, firstPairFamily_toFerrers S _ _ hn hm, ← Category.assoc, h]
  · apply familyToFerrers_injective (S := S) hm
    simp only [familyToFerrers_natural, secondPairFamily_toFerrers S _ _ hn hm, ← Category.assoc, h]

private theorem chartPair_algebraMaps (i j : PairIndex (n := n) (m := m))
    (a : Spec (CommRingCat.of T) ⟶ pairSpec S i)
    (b : Spec (CommRingCat.of T) ⟶ pairSpec S j)
    (h : a ≫ intoProduct S hn hm i = b ≫ intoProduct S hn hm j) :
    ∃ A : Algebra S T, letI := A
      ∃ (a' : PairRing S i.1 i.2 →ₐ[S] T) (b' : PairRing S j.1 j.2 →ₐ[S] T),
        Spec.map (CommRingCat.ofHom a'.toRingHom) = a ∧
          Spec.map (CommRingCat.ofHom b'.toRingHom) = b := by
  let A := ((Spec.preimage (a ≫ Spec.algebraMap S (PairRing S i.1 i.2))).hom).toAlgebra
  let _ : Algebra S T := A
  have ha : a ≫ Spec.algebraMap S (PairRing S i.1 i.2) = Spec.algebraMap S T :=
    (Spec.map_preimage _).symm
  have hb : b ≫ Spec.algebraMap S (PairRing S j.1 j.2) = Spec.algebraMap S T := by
    let π := pullback.fst (ferrersToBase S hn) (ferrersToBase S hm) ≫ ferrersToBase S hn
    calc
      _ = (b ≫ intoProduct S hn hm j) ≫ π := by
        rw [Category.assoc, chartPairInclusion_over_base]
      _ = (a ≫ intoProduct S hn hm i) ≫ π := congrArg (· ≫ π) h.symm
      _ = _ := by rw [Category.assoc, chartPairInclusion_over_base, ha]
  refine ⟨A, Spec.homEquivAlgHom ⟨a, ha⟩, Spec.homEquivAlgHom ⟨b, hb⟩, ?_, ?_⟩
  · exact congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply ⟨a, ha⟩)
  · exact congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply ⟨b, hb⟩)

private theorem test_disjoint_preimage_eq (i j : PairIndex (n := n) (m := m))
    (a : Spec (CommRingCat.of T) ⟶ pairSpec S i)
    (b : Spec (CommRingCat.of T) ⟶ pairSpec S j)
    (h : a ≫ intoProduct S hn hm i = b ≫ intoProduct S hn hm j) :
    a ⁻¹ᵁ chartPairDisjoint S i.1 i.2 = b ⁻¹ᵁ chartPairDisjoint S j.1 j.2 := by
  obtain ⟨A, a', b', ha, hb⟩ := chartPair_algebraMaps S hn hm i j a b h
  let _ : Algebra S T := A
  have hab := pairFamilies_agree S hn hm i j a' b' (by rw [ha, hb, h])
  rw [← ha, ← hb]
  apply Opens.ext
  change (PrimeSpectrum.comap a'.toRingHom) ⁻¹'
      disjointLocus (firstPairFamily S i.1 i.2) (secondPairFamily S i.1 i.2) =
    (PrimeSpectrum.comap b'.toRingHom) ⁻¹'
      disjointLocus (firstPairFamily S j.1 j.2) (secondPairFamily S j.1 j.2)
  calc
    _ = disjointLocus ((firstPairFamily S i.1 i.2).baseChange a'.toRingHom)
      ((secondPairFamily S i.1 i.2).baseChange a'.toRingHom) := (disjointLocus_baseChange _ _ _).symm
    _ = disjointLocus ((firstPairFamily S j.1 j.2).baseChange b'.toRingHom)
      ((secondPairFamily S j.1 j.2).baseChange b'.toRingHom) := congrArg₂ disjointLocus hab.1 hab.2
    _ = _ := disjointLocus_baseChange _ _ _

section AffineUnion

variable {R : Type u} [CommRing R] [Algebra S R] [Algebra S T]
  (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)

private theorem disjointOpen_isIso (hc : IsCoprime F.ideal G.ideal) :
    IsIso (disjointOpen F G).ι := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  rw [Scheme.Opens.opensRange_ι]
  exact top_unique fun p _ ↦ (isCoprime_iff_forall_mem_disjointLocus F G).mp hc p

private theorem unionToFerrers_of_coprime (h : 0 < n + m) (hc : IsCoprime F.ideal G.ideal) :
    unionToFerrers (S := S) F G h =
      (disjointOpen F G).ι ≫ familyToFerrers (S := S) h (F.disjointUnion G hc) := by
  let r : DisjointBasic F G := ⟨1, fun p _ ↦ (isCoprime_iff_forall_mem_disjointLocus F G).mp hc p⟩
  let _ := disjointOpen_isIso F G hc
  have : IsIso (disjointPrincipal F G r ≫ (disjointOpen F G).ι) := by
    rw [disjointPrincipal_comp]
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [principalMap_opensRange]
    exact PrimeSpectrum.basicOpen_one
  let _ : IsIso (disjointPrincipal F G r) := IsIso.of_isIso_comp_right _ (disjointOpen F G).ι
  rw [← cancel_epi (disjointPrincipal F G r), unionToFerrers_restrict,
    disjointPrincipal_comp_assoc]
  change familyToFerrers (S := S) h (unionOnBasic F G r) =
    Spec.map (CommRingCat.ofHom (IsScalarTower.toAlgHom S R (Localization.Away r.val)).toRingHom) ≫
      familyToFerrers (S := S) h (F.disjointUnion G hc)
  rw [← familyToFerrers_natural h _ (IsScalarTower.toAlgHom S R (Localization.Away r.val))]
  apply congrArg (familyToFerrers h)
  rw [unionOnBasic, baseChange_disjointUnion]
  rfl

/-- A coefficient map factoring through the disjoint open pulls back a coprime pair. -/
theorem coprime_after_factoring (a : R →ₐ[S] T)
    (b : Spec (CommRingCat.of T) ⟶ disjointOpen F G)
    (hb : b ≫ (disjointOpen F G).ι = Spec.map (CommRingCat.ofHom a.toRingHom)) :
    IsCoprime (F.baseChange a.toRingHom).ideal (G.baseChange a.toRingHom).ideal := by
  rw [isCoprime_iff_forall_mem_disjointLocus, disjointLocus_baseChange]
  intro p
  have e : (disjointOpen F G).ι (b p) = Spec.map (CommRingCat.ofHom a.toRingHom) p :=
    congrArg (fun f : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R) ↦ f p) hb
  change Spec.map (CommRingCat.ofHom a.toRingHom) p ∈ (disjointOpen F G : Set (Spec _))
  exact (congrArg (· ∈ disjointOpen F G) e).mp (b p).property

/-- At an affine point of the disjoint open, the union morphism classifies the
disjoint union after coefficient change. -/
theorem unionToFerrers_on_affine (h : 0 < n + m) (a : R →ₐ[S] T)
    (b : Spec (CommRingCat.of T) ⟶ disjointOpen F G)
    (hb : b ≫ (disjointOpen F G).ι = Spec.map (CommRingCat.ofHom a.toRingHom)) :
    b ≫ unionToFerrers (S := S) F G h =
      familyToFerrers (S := S) h ((F.baseChange a.toRingHom).disjointUnion (G.baseChange a.toRingHom)
        (coprime_after_factoring S F G a b hb)) := by
  let U := disjointOpen (F.baseChange a.toRingHom) (G.baseChange a.toRingHom)
  let _ : IsIso U.ι := disjointOpen_isIso _ _ (coprime_after_factoring S F G a b hb)
  have hLift : U.ι ≫ b = disjointOpenMap F G a := by
    rw [← cancel_mono (disjointOpen F G).ι, Category.assoc, hb, disjointOpenMap_comp]
  rw [← cancel_epi U.ι, ← Category.assoc, hLift, ← unionToFerrers_natural,
    unionToFerrers_of_coprime]

end AffineUnion

private def affineCoverMap (Y : Scheme.{u}) (i : Y.affineCover.I₀) :
    Spec (Γ(Y.affineCover.X i, ⊤)) ⟶ Y :=
  (Y.affineCover.X i).isoSpec.inv ≫ Y.affineCover.f i

private theorem affineCoverMap_covers (Y : Scheme.{u}) (x : Y) :
    ∃ i y, affineCoverMap Y i y = x := by
  obtain ⟨i, y, hy⟩ := Y.affineCover.exists_eq x
  refine ⟨i, (Y.affineCover.X i).isoSpec.hom y, ?_⟩
  rw [affineCoverMap, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
  exact hy

private theorem overlap_disjoint_preimage_eq (i j : PairIndex (n := n) (m := m)) :
    pullback.fst (intoProduct S hn hm i) (intoProduct S hn hm j) ⁻¹ᵁ
      chartPairDisjoint S i.1 i.2 =
    pullback.snd (intoProduct S hn hm i) (intoProduct S hn hm j) ⁻¹ᵁ
      chartPairDisjoint S j.1 j.2 := by
  let f := intoProduct S hn hm i
  let g := intoProduct S hn hm j
  let Y := pullback f g
  apply Opens.ext
  ext x
  obtain ⟨k, y, rfl⟩ := affineCoverMap_covers Y x
  let a := affineCoverMap Y k ≫ pullback.fst f g
  let b := affineCoverMap Y k ≫ pullback.snd f g
  have h : a ≫ f = b ≫ g := by
    simp only [a, b, Category.assoc, pullback.condition]
  have h' := test_disjoint_preimage_eq (T := Γ(Y.affineCover.X k, ⊤)) S hn hm i j a b h
  change a y ∈ chartPairDisjoint S i.1 i.2 ↔ b y ∈ chartPairDisjoint S j.1 j.2
  exact SetLike.ext_iff.mp h' y

/-- The open subscheme of pairs of disjoint finite plane subschemes. -/
def disjointPairOpen : (ProductScheme).Opens :=
  ⨆ i : PairIndex (n := n) (m := m), intoProduct S hn hm i ''ᵁ chartPairDisjoint S i.1 i.2

/-- The global disjoint locus restricts to the affine disjoint locus in every chart pair. -/
theorem disjointPairOpen_preimage (i : PairIndex (n := n) (m := m)) :
    intoProduct S hn hm i ⁻¹ᵁ disjointPairOpen S hn hm = chartPairDisjoint S i.1 i.2 := by
  rw [disjointPairOpen, Scheme.Hom.preimage_iSup]
  apply le_antisymm
  · apply iSup_le
    intro j
    rw [← IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (IsPullback.of_hasPullback (intoProduct S hn hm i) (intoProduct S hn hm j)).flip,
      ← overlap_disjoint_preimage_eq S hn hm i j]
    exact Scheme.Hom.image_preimage_le _ _
  · rw [← Scheme.Hom.preimage_image_eq (intoProduct S hn hm i) (chartPairDisjoint S i.1 i.2)]
    exact le_iSup (fun j : PairIndex (n := n) (m := m) ↦
      intoProduct S hn hm i ⁻¹ᵁ intoProduct S hn hm j ''ᵁ chartPairDisjoint S j.1 j.2) i

private theorem pairDisjoint_range (i : PairIndex (n := n) (m := m)) :
    Set.range ((chartPairDisjoint S i.1 i.2).ι ≫ intoProduct S hn hm i) =
      (intoProduct S hn hm i ''ᵁ chartPairDisjoint S i.1 i.2 : Set (ProductScheme : Scheme)) := by
  change Set.range ((intoProduct S hn hm i) ∘ (chartPairDisjoint S i.1 i.2).ι) = _
  rw [Set.range_comp, Scheme.Opens.range_ι]
  rfl

/-- The inclusion of the affine disjoint locus into the global disjoint locus. -/
def disjointPairChartInclusion (i : PairIndex (n := n) (m := m)) :
    (chartPairDisjoint S i.1 i.2 : Scheme) ⟶ disjointPairOpen S hn hm :=
  IsOpenImmersion.lift (disjointPairOpen S hn hm).ι
    ((chartPairDisjoint S i.1 i.2).ι ≫ intoProduct S hn hm i) (by
      rw [pairDisjoint_range, Scheme.Opens.range_ι]
      change (intoProduct S hn hm i ''ᵁ chartPairDisjoint S i.1 i.2) ≤ disjointPairOpen S hn hm
      exact le_iSup (fun j : PairIndex (n := n) (m := m) ↦
        intoProduct S hn hm j ''ᵁ chartPairDisjoint S j.1 j.2) i)

@[reassoc]
theorem disjointPairChartInclusion_comp (i : PairIndex (n := n) (m := m)) :
    disjointPairChartInclusion S hn hm i ≫ (disjointPairOpen S hn hm).ι =
      (chartPairDisjoint S i.1 i.2).ι ≫ intoProduct S hn hm i :=
  IsOpenImmersion.lift_fac _ _ _

private theorem disjointPairChartInclusion_isOpenImmersion (i : PairIndex (n := n) (m := m)) :
    IsOpenImmersion (disjointPairChartInclusion S hn hm i) := by
  let _ : IsOpenImmersion (disjointPairChartInclusion S hn hm i ≫ (disjointPairOpen S hn hm).ι) := by
    rw [disjointPairChartInclusion_comp]
    infer_instance
  exact IsOpenImmersion.of_comp _ (disjointPairOpen S hn hm).ι

/-- The disjoint opens in the affine chart pairs cover the global disjoint locus. -/
abbrev disjointPairOpenCover : (disjointPairOpen S hn hm : Scheme).OpenCover where
  I₀ := PairIndex (n := n) (m := m)
  X i := chartPairDisjoint S i.1 i.2
  f := disjointPairChartInclusion S hn hm
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, disjointPairChartInclusion_isOpenImmersion S hn hm⟩
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property
    obtain ⟨y, hy⟩ := (pairDisjoint_range S hn hm i).ge hi
    refine ⟨i, y, (disjointPairOpen S hn hm).ι.isOpenEmbedding.injective ?_⟩
    change (disjointPairChartInclusion S hn hm i ≫ (disjointPairOpen S hn hm).ι) y = x.val
    rw [disjointPairChartInclusion_comp]
    exact hy

private theorem test_union_eq (i j : PairIndex (n := n) (m := m)) (h : 0 < n + m)
    (a : Spec (CommRingCat.of T) ⟶ chartPairDisjoint S i.1 i.2)
    (b : Spec (CommRingCat.of T) ⟶ chartPairDisjoint S j.1 j.2)
    (e : a ≫ disjointPairChartInclusion S hn hm i =
      b ≫ disjointPairChartInclusion S hn hm j) :
    a ≫ unionToFerrers (S := S) (firstPairFamily S i.1 i.2) (secondPairFamily S i.1 i.2) h =
      b ≫ unionToFerrers (S := S) (firstPairFamily S j.1 j.2) (secondPairFamily S j.1 j.2) h := by
  have ee : (a ≫ (chartPairDisjoint S i.1 i.2).ι) ≫ intoProduct S hn hm i =
      (b ≫ (chartPairDisjoint S j.1 j.2).ι) ≫ intoProduct S hn hm j := by
    let π := (disjointPairOpen S hn hm).ι
    calc
      _ = (a ≫ disjointPairChartInclusion S hn hm i) ≫ π := by
        rw [Category.assoc, Category.assoc, disjointPairChartInclusion_comp]
      _ = (b ≫ disjointPairChartInclusion S hn hm j) ≫ π := congrArg (· ≫ π) e
      _ = _ := by rw [Category.assoc, Category.assoc, disjointPairChartInclusion_comp]
  obtain ⟨A, a', b', ha, hb⟩ := chartPair_algebraMaps S hn hm i j _ _ ee
  let _ : Algebra S T := A
  have hab := pairFamilies_agree S hn hm i j a' b' (by rw [ha, hb, ee])
  rw [unionToFerrers_on_affine S _ _ h a' a ha.symm,
    unionToFerrers_on_affine S _ _ h b' b hb.symm]
  apply congrArg (familyToFerrers (S := S) h)
  apply AffineFamily.ext
  exact congrArg₂ (· ⊓ ·) (congrArg AffineFamily.ideal hab.1) (congrArg AffineFamily.ideal hab.2)

private theorem local_union_compatible (h : 0 < n + m)
    (i j : (disjointPairOpenCover S hn hm).I₀) :
    pullback.fst ((disjointPairOpenCover S hn hm).f i) ((disjointPairOpenCover S hn hm).f j) ≫
      unionToFerrers (S := S) (firstPairFamily S i.1 i.2) (secondPairFamily S i.1 i.2) h =
    pullback.snd ((disjointPairOpenCover S hn hm).f i) ((disjointPairOpenCover S hn hm).f j) ≫
      unionToFerrers (S := S) (firstPairFamily S j.1 j.2) (secondPairFamily S j.1 j.2) h := by
  change PairIndex (n := n) (m := m) at i j
  let f := disjointPairChartInclusion S hn hm i
  let g := disjointPairChartInclusion S hn hm j
  let Y := pullback f g
  apply Y.affineCover.hom_ext
  intro k
  rw [← cancel_epi ((Y.affineCover.X k).isoSpec.inv)]
  let a := affineCoverMap Y k ≫ pullback.fst f g
  let b := affineCoverMap Y k ≫ pullback.snd f g
  have he : a ≫ f = b ≫ g := by
    dsimp only [a, b]
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hTest : a ≫
      unionToFerrers (S := S) (firstPairFamily S i.1 i.2) (secondPairFamily S i.1 i.2) h =
      b ≫ unionToFerrers (S := S) (firstPairFamily S j.1 j.2) (secondPairFamily S j.1 j.2) h :=
    test_union_eq (T := Γ(Y.affineCover.X k, ⊤)) S hn hm i j h a b he
  simpa only [a, b, affineCoverMap, Category.assoc] using hTest

/-- Disjoint union as a morphism of the Hilbert schemes of points in the plane. -/
def globalUnionToFerrers (h : 0 < n + m) :
    (disjointPairOpen S hn hm : Scheme) ⟶ ferrersScheme S h :=
  (disjointPairOpenCover S hn hm).glueMorphisms
    (fun i ↦ unionToFerrers (S := S) (firstPairFamily S i.1 i.2) (secondPairFamily S i.1 i.2) h)
    (local_union_compatible S hn hm h)

/-- On each chart pair the global union morphism recovers the map classifying local union ideals. -/
@[reassoc]
theorem globalUnionToFerrers_restrict (h : 0 < n + m) (i : PairIndex (n := n) (m := m)) :
    disjointPairChartInclusion S hn hm i ≫ globalUnionToFerrers S hn hm h =
      unionToFerrers (S := S) (firstPairFamily S i.1 i.2) (secondPairFamily S i.1 i.2) h :=
  Scheme.Cover.ι_glueMorphisms (disjointPairOpenCover S hn hm) _ _ i

/-- The global disjoint-union morphism preserves the structural map to the coefficient base. -/
theorem globalUnionToFerrers_over_base (h : 0 < n + m) :
    globalUnionToFerrers S hn hm h ≫ ferrersToBase S h =
      (disjointPairOpen S hn hm).ι ≫ pullback.fst (ferrersToBase S hn) (ferrersToBase S hm) ≫
        ferrersToBase S hn := by
  apply (disjointPairOpenCover S hn hm).hom_ext
  intro i
  change PairIndex (n := n) (m := m) at i
  change disjointPairChartInclusion S hn hm i ≫ globalUnionToFerrers S hn hm h ≫ ferrersToBase S h =
    disjointPairChartInclusion S hn hm i ≫ (disjointPairOpen S hn hm).ι ≫
      pullback.fst (ferrersToBase S hn) (ferrersToBase S hm) ≫ ferrersToBase S hn
  rw [globalUnionToFerrers_restrict_assoc, unionToFerrers_over_base,
    disjointPairChartInclusion_comp_assoc, chartPairInclusion_over_base]

end QtSelection.Geometry.MonomialChart.Atlas
