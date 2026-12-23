import QtSelection.Geometry.AffineUnionGraph

/-!
# Naturality of the disjoint union morphism
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.AffineFamily

open MonomialChart.Atlas
open QuadraticChart (PlaneVar)

universe u

variable {S R T : Type u} [CommRing S] [CommRing R] [CommRing T] [Algebra S R] [Algebra S T]
  {n m : ℕ} (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m) (g : R →ₐ[S] T)

/-- Arbitrary base change induces a morphism on the disjoint loci. -/
def disjointOpenMap :
    (disjointOpen (F.baseChange g.toRingHom) (G.baseChange g.toRingHom) : Scheme) ⟶
      disjointOpen F G :=
  IsOpenImmersion.lift (disjointOpen F G).ι
    ((disjointOpen (F.baseChange g.toRingHom) (G.baseChange g.toRingHom)).ι ≫
      Spec.map (CommRingCat.ofHom g.toRingHom)) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    change PrimeSpectrum.comap g.toRingHom p.val ∈ disjointLocus F G
    have hp : p.val ∈ disjointLocus (F.baseChange g.toRingHom) (G.baseChange g.toRingHom) :=
      p.property
    rw [disjointLocus_baseChange] at hp
    exact hp)

@[reassoc (attr := simp)]
theorem disjointOpenMap_comp :
    disjointOpenMap F G g ≫ (disjointOpen F G).ι =
      (disjointOpen (F.baseChange g.toRingHom) (G.baseChange g.toRingHom)).ι ≫
        Spec.map (CommRingCat.ofHom g.toRingHom) :=
  IsOpenImmersion.lift_fac _ _ _

private abbrev mapDisjointBasic (r : DisjointBasic F G) :
    DisjointBasic (F.baseChange g.toRingHom) (G.baseChange g.toRingHom) :=
  ⟨g r.val, by
    rw [disjointLocus_baseChange]
    exact fun _ hp ↦ r.property hp⟩

private abbrev mapCover :
    (disjointOpen (F.baseChange g.toRingHom) (G.baseChange g.toRingHom) : Scheme).OpenCover where
  I₀ := DisjointBasic F G
  X r := Spec (CommRingCat.of (Localization.Away (g r.val)))
  f r := disjointPrincipal _ _ (mapDisjointBasic F G g r)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun r ↦ ?_⟩
    · intro p
      let q := PrimeSpectrum.comap g.toRingHom p.val
      have hq : q ∈ disjointLocus F G := by
        have hp : p.val ∈ disjointLocus (F.baseChange g.toRingHom) (G.baseChange g.toRingHom) :=
          p.property
        rw [disjointLocus_baseChange] at hp
        exact hp
      obtain ⟨_, ⟨r, rfl⟩, hr, hSub⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq
          (isOpen_disjointLocus F G)
      refine ⟨⟨r, hSub⟩, ?_⟩
      have hMem : p.val ∈ Set.range (principalMap (g r)) := by
        rw [← Scheme.Hom.coe_opensRange, principalMap_opensRange]
        exact hr
      obtain ⟨x, hx⟩ := hMem
      let a := mapDisjointBasic F G g ⟨r, hSub⟩
      let F' := F.baseChange g.toRingHom
      let G' := G.baseChange g.toRingHom
      refine ⟨x, (disjointOpen F' G').ι.isOpenEmbedding.injective ?_⟩
      change (disjointOpen F' G').ι (disjointPrincipal F' G' a x) = p.val
      rw [← Scheme.Hom.comp_apply, disjointPrincipal_comp]
      exact hx
    · change IsOpenImmersion (disjointPrincipal _ _ (mapDisjointBasic F G g r))
      infer_instance

private theorem localizationMap_comp (r : R) :
    (Localization.awayMap g.toRingHom r).comp (algebraMap R (Localization.Away r)) =
      (algebraMap T (Localization.Away (g r))).comp g.toRingHom :=
  IsLocalization.map_comp _

private theorem disjointPrincipal_map (r : DisjointBasic F G) :
    disjointPrincipal _ _ (mapDisjointBasic F G g r) ≫ disjointOpenMap F G g =
      Spec.map (CommRingCat.ofHom (Localization.awayMap g.toRingHom r.val)) ≫
        disjointPrincipal F G r := by
  rw [← cancel_mono (disjointOpen F G).ι, Category.assoc, Category.assoc,
    disjointOpenMap_comp, disjointPrincipal_comp_assoc, disjointPrincipal_comp,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    localizationMap_comp]

private theorem baseChange_unionOnBasic (r : DisjointBasic F G) :
    (unionOnBasic F G r).baseChange (Localization.awayMap g.toRingHom r.val) =
      unionOnBasic (F.baseChange g.toRingHom) (G.baseChange g.toRingHom)
        (mapDisjointBasic F G g r) := by
  rw [unionOnBasic, unionOnBasic, baseChange_disjointUnion]
  apply AffineFamily.ext
  simp only [disjointUnion_ideal]
  rw [baseChange_comp, baseChange_comp, baseChange_comp, baseChange_comp, localizationMap_comp]

/-- The union morphism commutes with arbitrary changes of affine base. -/
theorem unionToFerrers_natural (h : 0 < n + m) :
    unionToFerrers (S := S) (F.baseChange g.toRingHom) (G.baseChange g.toRingHom) h =
      disjointOpenMap F G g ≫ unionToFerrers (S := S) F G h := by
  apply (mapCover F G g).hom_ext
  intro r
  change disjointPrincipal _ _ (mapDisjointBasic F G g r) ≫ _ =
    disjointPrincipal _ _ (mapDisjointBasic F G g r) ≫ _
  rw [unionToFerrers_restrict, ← Category.assoc, disjointPrincipal_map,
    Category.assoc, unionToFerrers_restrict]
  change familyToFerrers h (unionOnBasic _ _ (mapDisjointBasic F G g r)) =
    Spec.map (CommRingCat.ofHom (Localization.awayMapₐ g r.val).toRingHom) ≫
      familyToFerrers h (unionOnBasic F G r)
  rw [← familyToFerrers_natural h _ (Localization.awayMapₐ g r.val)]
  exact congrArg (familyToFerrers h) (baseChange_unionOnBasic F G g r).symm

end QtSelection.Geometry.AffineFamily
