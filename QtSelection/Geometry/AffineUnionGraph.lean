import QtSelection.Geometry.AffineFamily.DisjointLocus
import QtSelection.Geometry.MonomialChart.Atlas.AffinePoint
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The union morphism on the disjoint locus of an affine base
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.AffineFamily

open MonomialChart.Atlas
open QuadraticChart (PlaneVar)

universe u

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
  {n m : ℕ} (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)

/-- The scheme open on which these two embedded families are disjoint. -/
def disjointOpen : (Spec (CommRingCat.of R)).Opens :=
  ⟨disjointLocus F G, isOpen_disjointLocus F G⟩

/-- For comaximal ideals the disjoint open is the whole base. -/
theorem disjointOpen_isIso_of_coprime (hc : IsCoprime F.ideal G.ideal) :
    IsIso (disjointOpen F G).ι := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  rw [Scheme.Opens.opensRange_ι]
  exact top_unique fun p _ ↦ (isCoprime_iff_forall_mem_disjointLocus F G).mp hc p

/-- Principal opens contained in the disjoint locus. -/
abbrev DisjointBasic :=
  {r : R // (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ⊆ disjointLocus F G}

/-- The canonical principal-open immersion into the disjoint locus. -/
def disjointPrincipal (r : DisjointBasic F G) :
    Spec (CommRingCat.of (Localization.Away r.val)) ⟶ disjointOpen F G :=
  IsOpenImmersion.lift (disjointOpen F G).ι (principalMap r.val) (by
    rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, principalMap_opensRange]
    exact r.property)

@[reassoc (attr := simp)]
theorem disjointPrincipal_comp (r : DisjointBasic F G) :
    disjointPrincipal F G r ≫ (disjointOpen F G).ι = principalMap r.val :=
  IsOpenImmersion.lift_fac _ _ _

instance (r : DisjointBasic F G) : IsOpenImmersion (disjointPrincipal F G r) := by
  let : IsOpenImmersion (disjointPrincipal F G r ≫ (disjointOpen F G).ι) := by
    rw [disjointPrincipal_comp]
    infer_instance
  exact IsOpenImmersion.of_comp _ (disjointOpen F G).ι

private abbrev disjointCover : (disjointOpen F G : Scheme).OpenCover where
  I₀ := DisjointBasic F G
  X r := Spec (CommRingCat.of (Localization.Away r.val))
  f r := disjointPrincipal F G r
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun _ ↦ inferInstance⟩
    intro p
    let q := (disjointOpen F G).ι p
    have hq : q ∈ disjointLocus F G := by
      change q ∈ (disjointOpen F G : Set _)
      rw [← Scheme.Opens.range_ι]
      exact ⟨p, rfl⟩
    obtain ⟨_, ⟨r, rfl⟩, hr, hSub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq
        (isOpen_disjointLocus F G)
    refine ⟨⟨r, hSub⟩, ?_⟩
    have hMem : q ∈ Set.range (principalMap r) := by
      rw [← Scheme.Hom.coe_opensRange, principalMap_opensRange]
      exact hr
    obtain ⟨x, hx⟩ := hMem
    refine ⟨x, (disjointOpen F G).ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, disjointPrincipal_comp]
    exact hx

/-- The principal opens contained in the affine disjoint locus cover it. -/
abbrev disjointPrincipalCover : (disjointOpen F G : Scheme).OpenCover :=
  disjointCover F G

/-- The localized family ideals are coprime on any principal open in the disjoint locus. -/
theorem baseChange_coprime_on_disjointBasic (r : DisjointBasic F G) :
    IsCoprime (F.baseChange (algebraMap R (Localization.Away r.val))).ideal
      (G.baseChange (algebraMap R (Localization.Away r.val))).ideal := by
  rw [isCoprime_iff_forall_mem_disjointLocus, disjointLocus_baseChange]
  intro p
  apply r.property
  have hp : principalMap r.val p ∈ (principalMap r.val).opensRange := ⟨p, rfl⟩
  rw [principalMap_opensRange] at hp
  exact hp

/-- The embedded disjoint union on a principal open of the base. -/
def unionOnBasic (r : DisjointBasic F G) :
    AffineFamily PlaneVar (Localization.Away r.val) (n + m) :=
  (F.baseChange _).disjointUnion (G.baseChange _) (baseChange_coprime_on_disjointBasic F G r)

private theorem unionOnBasic_restrict (r s : DisjointBasic F G) :
    (unionOnBasic F G r).baseChange (firstPrincipalRestriction r.val s.val) =
      (unionOnBasic F G s).baseChange (secondPrincipalRestriction r.val s.val) := by
  rw [unionOnBasic, unionOnBasic, baseChange_disjointUnion, baseChange_disjointUnion]
  apply AffineFamily.ext
  simp only [disjointUnion_ideal]
  rw [baseChange_comp, baseChange_comp, baseChange_comp, baseChange_comp,
    firstPrincipalRestriction_comp, secondPrincipalRestriction_comp]

private def disjointOverlapIso (r s : DisjointBasic F G) :
    pullback (principalMap r.val) (principalMap s.val) ≅
      pullback (disjointPrincipal F G r) (disjointPrincipal F G s) where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    rw [← cancel_mono (disjointOpen F G).ι, Category.assoc, Category.assoc,
      disjointPrincipal_comp, disjointPrincipal_comp, pullback.condition])
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    rw [← disjointPrincipal_comp F G r, ← disjointPrincipal_comp F G s,
      ← Category.assoc, ← Category.assoc, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

private theorem unionOnBasic_compatible (h : 0 < n + m) (r s : DisjointBasic F G) :
    pullback.fst ((disjointCover F G).f r) ((disjointCover F G).f s) ≫
        familyToFerrers (S := S) h (unionOnBasic F G r) =
      pullback.snd ((disjointCover F G).f r) ((disjointCover F G).f s) ≫
        familyToFerrers (S := S) h (unionOnBasic F G s) := by
  rw [← cancel_epi ((principalOverlapIso r.val s.val).hom ≫ (disjointOverlapIso F G r s).hom)]
  simp only [disjointCover, Category.assoc, disjointOverlapIso, pullback.lift_fst_assoc,
    pullback.lift_snd_assoc, principalOverlapIso_hom_fst_assoc, principalOverlapIso_hom_snd_assoc]
  change Spec.map (CommRingCat.ofHom (firstPrincipalAlgHom (S := S) r.val s.val).toRingHom) ≫
        familyToFerrers h (unionOnBasic F G r) =
      Spec.map (CommRingCat.ofHom (secondPrincipalAlgHom (S := S) r.val s.val).toRingHom) ≫
        familyToFerrers h (unionOnBasic F G s)
  rw [← familyToFerrers_natural h _ (firstPrincipalAlgHom (S := S) r.val s.val),
    ← familyToFerrers_natural h _ (secondPrincipalAlgHom (S := S) r.val s.val)]
  change familyToFerrers h ((unionOnBasic F G r).baseChange
      (firstPrincipalRestriction r.val s.val)) = familyToFerrers h ((unionOnBasic F G s).baseChange
      (secondPrincipalRestriction r.val s.val))
  rw [unionOnBasic_restrict F G r s]

/-- The union of the two families defines a morphism from the disjoint locus
to the Ferrers scheme for the sum of the lengths. -/
def unionToFerrers (h : 0 < n + m) : (disjointOpen F G : Scheme) ⟶ ferrersScheme S h :=
  (disjointCover F G).glueMorphisms (fun r ↦ familyToFerrers h (unionOnBasic F G r))
    (unionOnBasic_compatible F G h)

/-- The glued morphism classifies the actual union ideal on every principal
open in the disjoint locus. -/
theorem unionToFerrers_restrict (h : 0 < n + m) (r : DisjointBasic F G) :
    disjointPrincipal F G r ≫ unionToFerrers (S := S) F G h =
      familyToFerrers h (unionOnBasic F G r) := by
  unfold unionToFerrers
  exact Scheme.Cover.ι_glueMorphisms (disjointCover F G)
    (fun a ↦ familyToFerrers h (unionOnBasic F G a)) (unionOnBasic_compatible F G h) r

/-- The disjoint union is a morphism over the prescribed coefficient base. -/
theorem unionToFerrers_over_base (h : 0 < n + m) :
    unionToFerrers (S := S) F G h ≫ ferrersToBase S h =
      (disjointOpen F G).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap S R)) := by
  apply (disjointCover F G).hom_ext
  intro r
  rw [unionToFerrers, Scheme.Cover.ι_glueMorphisms_assoc, familyToFerrers_over_base,
    disjointPrincipal_comp_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- The graph of disjoint union relative to the given affine base. -/
def unionGraphMap (h : 0 < n + m) :
    (disjointOpen F G : Scheme) ⟶ pullback
      (Spec.map (CommRingCat.ofHom (algebraMap S R))) (ferrersToBase S h) :=
  pullback.lift (disjointOpen F G).ι (unionToFerrers F G h)
    (unionToFerrers_over_base F G h).symm

@[reassoc (attr := simp)]
theorem unionGraphMap_fst (h : 0 < n + m) :
    unionGraphMap (S := S) F G h ≫ pullback.fst _ _ = (disjointOpen F G).ι :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem unionGraphMap_snd (h : 0 < n + m) :
    unionGraphMap (S := S) F G h ≫ pullback.snd _ _ = unionToFerrers F G h :=
  pullback.lift_snd _ _ _

instance (h : 0 < n + m) : Mono (unionGraphMap (S := S) F G h) := by
  constructor
  intro Z f g e
  apply (cancel_mono (disjointOpen F G).ι).mp
  simpa only [Category.assoc, unionGraphMap_fst] using
    congrArg (fun a ↦ a ≫ pullback.fst _ _) e

end QtSelection.Geometry.AffineFamily
