import QtSelection.Geometry.MonomialChart.Atlas
import QtSelection.Geometry.MonomialChart.Atlas.PrincipalOpen
import QtSelection.Geometry.MonomialChart.Representable.TripleTransition

/-!
# Gluing the affine monomial charts

The product of the two overlap determinants defines the intersection of two
principal opens in a chart. This identifies mathlib's pullback of the two
inclusions with the spectrum of the triple-overlap localization, where chart
changes already satisfy the algebraic cocycle.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : Type u) [CommRing S]

private abbrev specMap {A B : Type u} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (f : A →ₐ[S] B) :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom f.toRingHom)

/-- The common overlap of three monomial bases, expressed in the first basis. -/
abbrev tripleOverlap (w v z : ι → ℕ × ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (TripleOverlapRing S w v z))

/-- The inclusion of the common overlap in its first chart. -/
def tripleInclusion (w v z : ι → ℕ × ℕ) : tripleOverlap S w v z ⟶ chart S w :=
  specMap S (tripleOverlapInclusion S w v z)

instance tripleInclusion_isOpenImmersion (w v z : ι → ℕ × ℕ) :
    IsOpenImmersion (tripleInclusion S w v z) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap (CoordinateRing S w) (TripleOverlapRing S w v z))))
  infer_instance

/-- The triple-overlap localization models the intersection of the two overlap opens. -/
def triplePullbackIso (w v z : ι → ℕ × ℕ) :
    tripleOverlap S w v z ≅ pullback (inclusion S w v) (inclusion S w z) :=
  principalOverlapIso (overlapDeterminant S w v) (overlapDeterminant S w z)

private theorem triplePullbackIso_hom_comp_inclusion (w v z : ι → ℕ × ℕ) :
    (triplePullbackIso S w v z).hom ≫
      pullback.fst (inclusion S w v) (inclusion S w z) ≫ inclusion S w v =
    tripleInclusion S w v z :=
  principalOverlapIso_hom_comp (overlapDeterminant S w v) (overlapDeterminant S w z)

@[reassoc]
theorem triplePullbackIso_hom_fst (w v z : ι → ℕ × ℕ) :
    (triplePullbackIso S w v z).hom ≫ pullback.fst (inclusion S w v) (inclusion S w z) =
      Spec.map (CommRingCat.ofHom (firstPairInTriple S w v z).toRingHom) := by
  rw [← cancel_mono (inclusion S w v), Category.assoc, triplePullbackIso_hom_comp_inclusion]
  change specMap S (tripleOverlapInclusion S w v z) =
    specMap S (firstPairInTriple S w v z) ≫ specMap S (overlapInclusion S w v)
  rw [spec_algHom_comp, firstPairInTriple_comp_inclusion]

@[reassoc]
theorem triplePullbackIso_hom_snd (w v z : ι → ℕ × ℕ) :
    (triplePullbackIso S w v z).hom ≫ pullback.snd (inclusion S w v) (inclusion S w z) =
      Spec.map (CommRingCat.ofHom (secondPairInTriple S w v z).toRingHom) := by
  rw [← cancel_mono (inclusion S w z), Category.assoc, ← pullback.condition,
    triplePullbackIso_hom_comp_inclusion]
  change specMap S (tripleOverlapInclusion S w v z) =
    specMap S (secondPairInTriple S w v z) ≫ specMap S (overlapInclusion S w z)
  rw [spec_algHom_comp, secondPairInTriple_comp_inclusion]

/-- The cyclic chart change between the three descriptions of a common overlap. -/
def tripleTransition (w v z : ι → ℕ × ℕ) :
    pullback (inclusion S w v) (inclusion S w z) ⟶
      pullback (inclusion S v z) (inclusion S v w) :=
  (triplePullbackIso S w v z).inv ≫ specMap S (tripleChangeChart S w v z) ≫
    (triplePullbackIso S v z w).hom

theorem tripleTransition_fac (w v z : ι → ℕ × ℕ) {i j : ι}
    (hw : w i = (0, 0)) (hv : v j = (0, 0)) :
    tripleTransition S w v z ≫ pullback.snd (inclusion S v z) (inclusion S v w) =
      pullback.fst (inclusion S w v) (inclusion S w z) ≫ transition S w v := by
  rw [← cancel_epi (triplePullbackIso S w v z).hom, triplePullbackIso_hom_fst_assoc]
  simp only [tripleTransition, Iso.hom_inv_id_assoc, Category.assoc, triplePullbackIso_hom_snd]
  change specMap S (tripleChangeChart S w v z) ≫ specMap S (secondPairInTriple S v z w) =
    specMap S (firstPairInTriple S w v z) ≫ specMap S (changeOverlapChart S w v)
  rw [spec_algHom_comp, spec_algHom_comp, tripleChangeChart_comp_secondPair S w v z hw hv]

theorem tripleTransition_cocycle (w v z : ι → ℕ × ℕ) {i j k : ι}
    (hw : w i = (0, 0)) (hv : v j = (0, 0)) (hz : z k = (0, 0)) :
    tripleTransition S w v z ≫ tripleTransition S v z w ≫ tripleTransition S z w v = 𝟙 _ := by
  simp only [tripleTransition, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (specMap S (tripleChangeChart S v z w)),
    ← Category.assoc (specMap S (tripleChangeChart S w v z)),
    spec_algHom_comp, spec_algHom_comp, ← AlgHom.comp_assoc,
    tripleChangeChart_cocycle S w v z hw hv hz]
  simp [Spec.map_id]

variable {J : Type u} (words : J → ι → ℕ × ℕ)
  (hasOne : ∀ j, ∃ i, words j i = (0, 0))

/-- Glue the monomial charts along the principal opens where both bases are valid. -/
def glueData : Scheme.GlueData where
  J := J
  U := fun j ↦ chart S (words j)
  V := fun p ↦ overlap S (words p.1) (words p.2)
  f i j := inclusion S (words i) (words j)
  f_mono i j := inferInstance
  f_hasPullback i j k := inferInstance
  f_id i := inferInstance
  t i j := transition S (words i) (words j)
  t_id i := transition_self S (words i)
  t' i j k := tripleTransition S (words i) (words j) (words k)
  t_fac i j k := by
    obtain ⟨_, hi⟩ := hasOne i
    obtain ⟨_, hj⟩ := hasOne j
    exact tripleTransition_fac S (words i) (words j) (words k) hi hj
  cocycle i j k := by
    obtain ⟨_, hi⟩ := hasOne i
    obtain ⟨_, hj⟩ := hasOne j
    obtain ⟨_, hk⟩ := hasOne k
    exact tripleTransition_cocycle S (words i) (words j) (words k) hi hj hk
  f_open i j := inferInstance

/-- The scheme obtained from the affine monomial charts. -/
abbrev glued : Scheme.{u} :=
  (glueData S words hasOne).glued

/-- The inclusion of a chart in the glued scheme. -/
abbrev chartInGlued (j : J) : chart S (words j) ⟶ glued S words hasOne :=
  (glueData S words hasOne).ι j

instance chartInGlued_isOpenImmersion (j : J) : IsOpenImmersion (chartInGlued S words hasOne j) :=
  (glueData S words hasOne).ι_isOpenImmersion j

theorem chartInGlued_jointly_surjective (x : glued S words hasOne) :
    ∃ (j : J) (y : chart S (words j)), chartInGlued S words hasOne j y = x :=
  (glueData S words hasOne).ι_jointly_surjective x

/-- The structural maps of the affine charts descend to the glued scheme. -/
def gluedToBase : glued S words hasOne ⟶ Spec (CommRingCat.of S) :=
  Multicoequalizer.desc (glueData S words hasOne).toGlueData.diagram _
    (fun j ↦ chartToBase S (words j)) (fun p ↦
      ((Category.assoc _ _ _).trans (transition_over_base S (words p.1) (words p.2))).symm)

@[reassoc]
theorem chartInGlued_comp_gluedToBase (j : J) :
    chartInGlued S words hasOne j ≫ gluedToBase S words hasOne = chartToBase S (words j) :=
  Multicoequalizer.π_desc _ _ _ _ _

end QtSelection.Geometry.MonomialChart.Atlas
