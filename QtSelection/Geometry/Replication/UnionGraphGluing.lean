import QtSelection.Geometry.Replication.AffineFamilyGluing
import QtSelection.Geometry.Replication.AffineDisjointOpen
import QtSelection.Geometry.Replication.GraphClosure

/-!
# Morphisms of the global union graph

Natural operations on the two inputs and the output induce a morphism of
union graph closures whenever they preserve comaximality and disjoint union
on affine families.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas
open QuadraticChart (PlaneVar)

universe u

/-- Three affine family operations compatible with disjoint union. -/
structure AffineUnionTransform (S : Type u) [CommRing S] (n m n' m' : ℕ) where
  left : affineFamilyFunctor S n ⟶ affineFamilyFunctor S n'
  right : affineFamilyFunctor S m ⟶ affineFamilyFunctor S m'
  output : affineFamilyFunctor S (n + m) ⟶ affineFamilyFunctor S (n' + m')
  coprime (A : CommAlgCat.{u} S) (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)
    (h : IsCoprime F.ideal G.ideal) : IsCoprime (left.app A F).ideal (right.app A G).ideal
  disjointUnion (A : CommAlgCat.{u} S) (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)
    (h : IsCoprime F.ideal G.ideal) :
    output.app A (F.disjointUnion G h) =
      (left.app A F).disjointUnion (right.app A G) (coprime A F G h)

section TriplePoint

variable {S A : Type u} [CommRing S] [CommRing A] [Algebra S A] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m)
variable (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)
variable (K : AffineFamily PlaneVar A (n + m))

/-- The affine point of the ambient graph product given by three families. -/
def familyTripleToFerrers : Spec (CommRingCat.of A) ⟶ unionGraphAmbient S hn hm (Nat.add_pos_left hn m) :=
  pullback.lift (familyPairToFerrers hn hm F G) (familyToFerrers (Nat.add_pos_left hn m) K) (by
    rw [inputPairToBase, familyPairToFerrers_fst_assoc, familyToFerrers_over_base,
      familyToFerrers_over_base])

@[reassoc (attr := simp)]
theorem familyTripleToFerrers_fst : familyTripleToFerrers (S := S) hn hm F G K ≫ pullback.fst _ _ =
    familyPairToFerrers hn hm F G :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem familyTripleToFerrers_snd : familyTripleToFerrers (S := S) hn hm F G K ≫ pullback.snd _ _ =
    familyToFerrers (Nat.add_pos_left hn m) K :=
  pullback.lift_snd _ _ _

end TriplePoint

namespace AffineUnionTransform

set_option backward.isDefEq.respectTransparency false

variable {S : Type u} [CommRing S] {n m n' m' : ℕ} (T : AffineUnionTransform S n m n' m')
variable (hn : 0 < n) (hm : 0 < m) (hn' : 0 < n') (hm' : 0 < m')

local notation "hsum" => Nat.add_pos_left hn m
local notation "hsum'" => Nat.add_pos_left hn' m'
local notation "transformL" => affineFamilyTransformFerrersMorphism hn hn' T.left
local notation "transformR" => affineFamilyTransformFerrersMorphism hm hm' T.right
local notation "transformO" => affineFamilyTransformFerrersMorphism hsum hsum' T.output

/-- Apply the input operations on the relative product of Hilbert schemes. -/
def pairMorphism : inputPair S hn hm ⟶ inputPair S hn' hm' :=
  pullback.lift (pullback.fst _ _ ≫ transformL) (pullback.snd _ _ ≫ transformR)
    (by simp only [Category.assoc, affineFamilyTransformFerrersMorphism_over_base, pullback.condition])

@[reassoc (attr := simp)]
theorem pairMorphism_fst : T.pairMorphism hn hm hn' hm' ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ transformL :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pairMorphism_snd : T.pairMorphism hn hm hn' hm' ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ transformR :=
  pullback.lift_snd _ _ _

theorem pairMorphism_over_base :
    T.pairMorphism hn hm hn' hm' ≫ inputPairToBase S hn' hm' = inputPairToBase S hn hm := by
  simp only [inputPairToBase, pairMorphism_fst_assoc, affineFamilyTransformFerrersMorphism_over_base]

theorem pairMorphism_apply {A : Type u} [CommRing A] [Algebra S A]
    (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m) :
    familyPairToFerrers (S := S) hn hm F G ≫ T.pairMorphism hn hm hn' hm' =
      familyPairToFerrers (S := S) hn' hm' (T.left.app (CommAlgCat.of S A) F)
        (T.right.app (CommAlgCat.of S A) G) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pairMorphism_fst, familyPairToFerrers_fst_assoc,
      familyPairToFerrers_fst, affineFamilyTransformFerrersMorphism_apply]
  · rw [Category.assoc, pairMorphism_snd, familyPairToFerrers_snd_assoc,
      familyPairToFerrers_snd, affineFamilyTransformFerrersMorphism_apply]

private theorem disjointMorphism_on_affine (A : CommRingCat.{u})
    (a : Spec A ⟶ disjointPairOpen S hn hm) :
    ∃ b : Spec A ⟶ disjointPairOpen S hn' hm',
      b ≫ (disjointPairOpen S hn' hm').ι = a ≫ (disjointPairOpen S hn hm).ι ≫
        T.pairMorphism hn hm hn' hm' ∧
      b ≫ globalUnionToFerrers S hn' hm' hsum' = a ≫ globalUnionToFerrers S hn hm hsum ≫ transformO := by
  let p := a ≫ (disjointPairOpen S hn hm).ι ≫ inputPairToBase S hn hm
  let _ : Algebra S A := affinePointAlgebra p
  have ha : a ≫ (disjointPairOpen S hn hm).ι ≫ inputPairToBase S hn hm = Spec.algebraMap S A :=
    (affinePointAlgebra_map p).symm
  obtain ⟨F, G, hc, ha⟩ := exists_familyPairToDisjointOpen_eq (R := A) hn hm a ha
  let B := CommAlgCat.of S A
  refine ⟨familyPairToDisjointOpen (S := S) hn' hm' (T.left.app B F) (T.right.app B G)
    (T.coprime B F G hc), ?_, ?_⟩
  · rw [← ha, familyPairToDisjointOpen_comp, familyPairToDisjointOpen_comp_assoc, pairMorphism_apply]
  · rw [← ha, familyPairToDisjointOpen_comp_globalUnionToFerrers,
      familyPairToDisjointOpen_comp_globalUnionToFerrers_assoc,
      affineFamilyTransformFerrersMorphism_apply, T.disjointUnion]

/-- The input map restricts to the global open of disjoint pairs. -/
def disjointMorphism : (disjointPairOpen S hn hm : Scheme) ⟶ disjointPairOpen S hn' hm' :=
  IsOpenImmersion.lift (disjointPairOpen S hn' hm').ι
    ((disjointPairOpen S hn hm).ι ≫ T.pairMorphism hn hm hn' hm') (by
      rintro _ ⟨x, rfl⟩
      let X : Scheme := disjointPairOpen S hn hm
      obtain ⟨i, y, rfl⟩ := X.affineOpenCover.openCover.exists_eq x
      change X.affineOpenCover.I₀ at i
      let a := X.affineOpenCover.f i
      obtain ⟨b, hb, _⟩ := T.disjointMorphism_on_affine hn hm hn' hm' (X.affineOpenCover.X i) a
      refine ⟨b y, ?_⟩
      exact congrArg (fun f : Spec (X.affineOpenCover.X i) ⟶ inputPair S hn' hm' ↦ f y) hb)

@[reassoc (attr := simp)]
theorem disjointMorphism_comp :
    T.disjointMorphism hn hm hn' hm' ≫ (disjointPairOpen S hn' hm').ι =
      (disjointPairOpen S hn hm).ι ≫ T.pairMorphism hn hm hn' hm' :=
  IsOpenImmersion.lift_fac _ _ _

/-- The map between disjoint opens commutes with actual disjoint union. -/
theorem disjointMorphism_union :
    T.disjointMorphism hn hm hn' hm' ≫ globalUnionToFerrers S hn' hm' hsum' =
      globalUnionToFerrers S hn hm hsum ≫ transformO := by
  apply schemeHom_ext_of_affine
  intro A a
  obtain ⟨b, hb, hu⟩ := T.disjointMorphism_on_affine hn hm hn' hm' A a
  have hLift : a ≫ T.disjointMorphism hn hm hn' hm' = b := by
    apply (cancel_mono (disjointPairOpen S hn' hm').ι).mp
    rw [Category.assoc, disjointMorphism_comp, hb]
  rw [← Category.assoc, hLift, hu]

/-- Apply the input and output operations on the ambient relative triple product. -/
def ambientMorphism : unionGraphAmbient S hn hm hsum ⟶ unionGraphAmbient S hn' hm' hsum' :=
  pullback.lift (pullback.fst _ _ ≫ T.pairMorphism hn hm hn' hm') (pullback.snd _ _ ≫ transformO)
    (by
      simp only [Category.assoc]
      rw [T.pairMorphism_over_base hn hm hn' hm', affineFamilyTransformFerrersMorphism_over_base]
      exact pullback.condition)

@[reassoc (attr := simp)]
theorem ambientMorphism_fst : T.ambientMorphism hn hm hn' hm' ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ T.pairMorphism hn hm hn' hm' :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem ambientMorphism_snd : T.ambientMorphism hn hm hn' hm' ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ transformO :=
  pullback.lift_snd _ _ _

/-- On an affine triple, the ambient map applies the three prescribed operations. -/
theorem ambientMorphism_apply {A : Type u} [CommRing A] [Algebra S A]
    (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)
    (K : AffineFamily PlaneVar A (n + m)) :
    familyTripleToFerrers (S := S) hn hm F G K ≫ T.ambientMorphism hn hm hn' hm' =
      familyTripleToFerrers (S := S) hn' hm' (T.left.app (CommAlgCat.of S A) F)
        (T.right.app (CommAlgCat.of S A) G) (T.output.app (CommAlgCat.of S A) K) := by
  apply pullback.hom_ext
  · rw [Category.assoc, ambientMorphism_fst, familyTripleToFerrers_fst_assoc,
      familyTripleToFerrers_fst, pairMorphism_apply]
  · rw [Category.assoc, ambientMorphism_snd, familyTripleToFerrers_snd_assoc,
      familyTripleToFerrers_snd, affineFamilyTransformFerrersMorphism_apply]

/-- The ambient map takes the original disjoint union graph to the target graph. -/
theorem graph_ambientMorphism :
    globalUnionGraphMap S hn hm hsum ≫ T.ambientMorphism hn hm hn' hm' =
      T.disjointMorphism hn hm hn' hm' ≫ globalUnionGraphMap S hn' hm' hsum' := by
  apply pullback.hom_ext
  · simp only [Category.assoc, ambientMorphism_fst, globalUnionGraphMap_fst_assoc,
      globalUnionGraphMap_fst, disjointMorphism_comp]
  · simp only [Category.assoc, ambientMorphism_snd, globalUnionGraphMap_snd_assoc,
      globalUnionGraphMap_snd, disjointMorphism_union]

/-- The induced map of scheme-theoretic global union graph closures. -/
def closureMorphism :
    globalUnionGraphClosure S hn hm hsum ⟶ globalUnionGraphClosure S hn' hm' hsum' :=
  mapGlobalUnionGraphClosure (T.disjointMorphism hn hm hn' hm') (T.ambientMorphism hn hm hn' hm')
    (T.graph_ambientMorphism hn hm hn' hm')

@[reassoc (attr := simp)]
theorem closureMorphism_imageι :
    T.closureMorphism hn hm hn' hm' ≫ (globalUnionGraphMap S hn' hm' hsum').imageι =
      (globalUnionGraphMap S hn hm hsum).imageι ≫ T.ambientMorphism hn hm hn' hm' :=
  mapGlobalUnionGraphClosure_imageι _ _ _

@[reassoc (attr := simp)]
theorem toImage_closureMorphism :
    (globalUnionGraphMap S hn hm hsum).toImage ≫ T.closureMorphism hn hm hn' hm' =
      T.disjointMorphism hn hm hn' hm' ≫ (globalUnionGraphMap S hn' hm' hsum').toImage :=
  toImage_mapGlobalUnionGraphClosure _ _ _

end AffineUnionTransform

end QtSelection.Geometry.Replication
