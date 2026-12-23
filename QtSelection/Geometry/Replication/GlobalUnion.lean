import QtSelection.Geometry.Replication.HilbertScheme
import QtSelection.Geometry.Replication.UnionGraphGluing

/-!
# Horizontal pullback of the global union graph

Horizontal pullback sends actual disjoint pairs to disjoint pairs and commutes
with their union. It therefore takes the global union graph closure into the
stretched graph closure as a morphism of schemes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas
open QuadraticChart (PlaneVar)

universe u

set_option backward.isDefEq.respectTransparency false

variable (S : Type u) [CommRing S] {N n m : ℕ} (hN : 0 < N)

/-- The affine transformation underlying horizontal replication of the graph. -/
def horizontalAffineUnionTransform : AffineUnionTransform S n m (N * n) (N * m) where
  left := horizontalPullbackNatTrans S hN rfl
  right := horizontalPullbackNatTrans S hN rfl
  output := horizontalPullbackNatTrans S hN (Nat.mul_add N n m)
  coprime A F G h := by
    change IsCoprime (namedHorizontalPullback hN F).ideal (namedHorizontalPullback hN G).ideal
    exact namedHorizontalPullback_coprime hN h
  disjointUnion A F G h := by
    simpa only [horizontalPullbackNatTrans_apply] using namedHorizontalPullback_disjointUnion hN F G h

variable (hn : 0 < n) (hm : 0 < m)

local notation "hn'" => Nat.mul_pos hN hn
local notation "hm'" => Nat.mul_pos hN hm
local notation "hsum" => Nat.add_pos_left hn m
local notation "hsum'" => Nat.add_pos_left hn' (N * m)
local notation "T" => horizontalAffineUnionTransform S hN

/-- Horizontal pullback of the disjoint open. -/
abbrev horizontalDisjointPairMorphism : (disjointPairOpen S hn hm : Scheme) ⟶ disjointPairOpen S hn' hm' :=
  (T).disjointMorphism hn hm hn' hm'

/-- Horizontal pullback commutes with the actual disjoint-union morphism. -/
@[reassoc]
theorem horizontalDisjointPairMorphism_union :
    horizontalDisjointPairMorphism S hN hn hm ≫ globalUnionToFerrers S hn' hm' hsum' =
      globalUnionToFerrers S hn hm hsum ≫ horizontalFerrersMorphism S hN hsum hsum' (Nat.mul_add N n m) :=
  (T).disjointMorphism_union hn hm hn' hm'

/-- Horizontal pullback on the ambient relative product of three Hilbert schemes. -/
abbrev horizontalUnionGraphAmbientMorphism :
    unionGraphAmbient S hn hm hsum ⟶ unionGraphAmbient S hn' hm' hsum' :=
  (T).ambientMorphism hn hm hn' hm'

/-- Horizontal pullback applies to each family in an affine point of the ambient product. -/
theorem horizontalUnionGraphAmbientMorphism_apply {A : Type u} [CommRing A] [Algebra S A]
    (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)
    (K : AffineFamily PlaneVar A (n + m)) :
    familyTripleToFerrers (S := S) hn hm F G K ≫ horizontalUnionGraphAmbientMorphism S hN hn hm =
      familyTripleToFerrers (S := S) hn' hm' (namedHorizontalPullback hN F)
        (namedHorizontalPullback hN G) (Nat.mul_add N n m ▸ namedHorizontalPullback hN K) := by
  simpa only [horizontalUnionGraphAmbientMorphism, horizontalAffineUnionTransform,
    horizontalPullbackNatTrans_apply] using
    (T).ambientMorphism_apply hn hm hn' hm' F G K

/-- Horizontal pullback on the two scheme-theoretic global union graph closures. -/
abbrev horizontalUnionGraphClosureMorphism :
    globalUnionGraphClosure S hn hm hsum ⟶ globalUnionGraphClosure S hn' hm' hsum' :=
  (T).closureMorphism hn hm hn' hm'

@[reassoc (attr := simp)]
theorem horizontalUnionGraphClosureMorphism_imageι :
    horizontalUnionGraphClosureMorphism S hN hn hm ≫ (globalUnionGraphMap S hn' hm' hsum').imageι =
      (globalUnionGraphMap S hn hm hsum).imageι ≫ horizontalUnionGraphAmbientMorphism S hN hn hm :=
  (T).closureMorphism_imageι hn hm hn' hm'

@[reassoc (attr := simp)]
theorem toImage_horizontalUnionGraphClosureMorphism :
    (globalUnionGraphMap S hn hm hsum).toImage ≫ horizontalUnionGraphClosureMorphism S hN hn hm =
      horizontalDisjointPairMorphism S hN hn hm ≫ (globalUnionGraphMap S hn' hm' hsum').toImage :=
  (T).toImage_closureMorphism hn hm hn' hm'

end QtSelection.Geometry.Replication
