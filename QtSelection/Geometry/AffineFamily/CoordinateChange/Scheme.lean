import QtSelection.Geometry.AffineFamily.CoordinateChange
import QtSelection.Geometry.Replication.UnionGraphGluing

/-!
# Coordinate automorphisms of the plane union graph

A polynomial coordinate change acts naturally on affine families. It induces
automorphisms of the plane Hilbert schemes, the disjoint-union graph, and its
scheme-theoretic closure. The formulas on affine points include nonreduced bases.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open Replication

universe u

variable {S : Type u} [CommRing S]

/-- A polynomial automorphism of the plane over the given base. -/
abbrev PlaneCoordinateAutomorphism (S : Type u) [CommRing S] :=
  MvPolynomial PlaneVar S ≃ₐ[S] MvPolynomial PlaneVar S

/-- Coordinate change of embedded plane families, natural in the affine base. -/
def coordinateChangeNatTrans (e : PlaneCoordinateAutomorphism S) (n : ℕ) :
    affineFamilyFunctor S n ⟶ affineFamilyFunctor S n where
  app A := ↾fun F ↦ F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e)
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro F
    exact (F.coordinateChange_baseChange_algHom f.hom e).symm

@[simp] theorem coordinateChangeNatTrans_apply (e : PlaneCoordinateAutomorphism S) {n : ℕ}
    (A : CommAlgCat.{u} S) (F : AffineFamily PlaneVar A n) :
    (coordinateChangeNatTrans e n).app A F =
      F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e) :=
  rfl

@[simp] theorem coordinateChangeNatTrans_refl (n : ℕ) :
    coordinateChangeNatTrans (AlgEquiv.refl : PlaneCoordinateAutomorphism S) n =
      𝟙 (affineFamilyFunctor S n) := by
  apply NatTrans.ext
  funext A
  apply ConcreteCategory.hom_ext
  intro F
  change AffineFamily PlaneVar A n at F
  change F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) AlgEquiv.refl) = F
  rw [PolynomialCoordinateChange.extend_refl, AffineFamily.coordinateChange_refl]

theorem coordinateChangeNatTrans_trans (e d : PlaneCoordinateAutomorphism S) (n : ℕ) :
    coordinateChangeNatTrans (e.trans d) n =
      coordinateChangeNatTrans e n ≫ coordinateChangeNatTrans d n := by
  apply NatTrans.ext
  funext A
  apply ConcreteCategory.hom_ext
  intro F
  change AffineFamily PlaneVar A n at F
  change F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) (e.trans d)) =
    (F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e)).coordinateChange
      (PolynomialCoordinateChange.extend (algebraMap S A) d)
  rw [PolynomialCoordinateChange.extend_trans, AffineFamily.coordinateChange_trans]

/-- The coordinate change on a positive-length plane Hilbert scheme. -/
abbrev coordinateChangeFerrers (e : PlaneCoordinateAutomorphism S) {n : ℕ} (hn : 0 < n) :
    ferrersScheme S hn ⟶ ferrersScheme S hn :=
  affineFamilyTransformFerrersMorphism hn hn (coordinateChangeNatTrans e n)

@[simp] theorem coordinateChangeFerrers_refl {n : ℕ} (hn : 0 < n) :
    coordinateChangeFerrers (AlgEquiv.refl : PlaneCoordinateAutomorphism S) hn = 𝟙 _ := by
  rw [coordinateChangeFerrers, coordinateChangeNatTrans_refl, affineFamilyTransformFerrersMorphism_id]

theorem coordinateChangeFerrers_trans {n : ℕ} (e d : PlaneCoordinateAutomorphism S) (hn : 0 < n) :
    coordinateChangeFerrers e hn ≫ coordinateChangeFerrers d hn =
      coordinateChangeFerrers (e.trans d) hn := by
  rw [coordinateChangeFerrers, coordinateChangeFerrers, coordinateChangeFerrers,
    coordinateChangeNatTrans_trans, affineFamilyTransformFerrersMorphism_comp]

/-- A common coordinate change takes a disjoint union to a disjoint union. -/
def coordinateChangeUnionTransform (e : PlaneCoordinateAutomorphism S) (n m : ℕ) :
    AffineUnionTransform S n m n m where
  left := coordinateChangeNatTrans e n
  right := coordinateChangeNatTrans e m
  output := coordinateChangeNatTrans e (n + m)
  coprime A _F _G h := AffineFamily.coordinateChange_coprime
    (PolynomialCoordinateChange.extend (algebraMap S A) e) h
  disjointUnion A F G h := AffineFamily.coordinateChange_disjointUnion
    (PolynomialCoordinateChange.extend (algebraMap S A) e) F G h

section UnionGraph

variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

local notation "hsum" => Nat.add_pos_left hn m

/-- The common coordinate change on the pair of plane Hilbert schemes. -/
abbrev coordinateChangeInputPair (e : PlaneCoordinateAutomorphism S) :
    inputPair S hn hm ⟶ inputPair S hn hm :=
  (coordinateChangeUnionTransform e n m).pairMorphism hn hm hn hm

/-- The common coordinate change on the open scheme of disjoint input pairs. -/
abbrev coordinateChangeDisjointPair (e : PlaneCoordinateAutomorphism S) :
    (disjointPairOpen S hn hm : Scheme) ⟶ disjointPairOpen S hn hm :=
  (coordinateChangeUnionTransform e n m).disjointMorphism hn hm hn hm

/-- The common coordinate change on the ambient triple of plane Hilbert schemes. -/
abbrev coordinateChangeUnionAmbient (e : PlaneCoordinateAutomorphism S) :
    unionGraphAmbient S hn hm hsum ⟶ unionGraphAmbient S hn hm hsum :=
  (coordinateChangeUnionTransform e n m).ambientMorphism hn hm hn hm

/-- The common coordinate change on the scheme-theoretic union graph closure. -/
abbrev coordinateChangeUnionClosure (e : PlaneCoordinateAutomorphism S) :
    globalUnionGraphClosure S hn hm hsum ⟶ globalUnionGraphClosure S hn hm hsum :=
  (coordinateChangeUnionTransform e n m).closureMorphism hn hm hn hm

/-- Coordinate change commutes with the actual disjoint-union morphism. -/
@[reassoc]
theorem coordinateChangeDisjointPair_union (e : PlaneCoordinateAutomorphism S) :
    coordinateChangeDisjointPair hn hm e ≫ globalUnionToFerrers S hn hm hsum =
      globalUnionToFerrers S hn hm hsum ≫ coordinateChangeFerrers e hsum :=
  (coordinateChangeUnionTransform e n m).disjointMorphism_union hn hm hn hm

@[reassoc (attr := simp)]
theorem coordinateChangeUnionClosure_imageι (e : PlaneCoordinateAutomorphism S) :
    coordinateChangeUnionClosure hn hm e ≫ (globalUnionGraphMap S hn hm hsum).imageι =
      (globalUnionGraphMap S hn hm hsum).imageι ≫ coordinateChangeUnionAmbient hn hm e :=
  (coordinateChangeUnionTransform e n m).closureMorphism_imageι hn hm hn hm

@[reassoc (attr := simp)]
theorem toImage_coordinateChangeUnionClosure (e : PlaneCoordinateAutomorphism S) :
    (globalUnionGraphMap S hn hm hsum).toImage ≫ coordinateChangeUnionClosure hn hm e =
      coordinateChangeDisjointPair hn hm e ≫ (globalUnionGraphMap S hn hm hsum).toImage :=
  (coordinateChangeUnionTransform e n m).toImage_closureMorphism hn hm hn hm

private theorem coordinateChangeInputPair_refl :
    coordinateChangeInputPair hn hm (AlgEquiv.refl : PlaneCoordinateAutomorphism S) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [AffineUnionTransform.pairMorphism_fst, Category.id_comp]
    change _ ≫ coordinateChangeFerrers (AlgEquiv.refl : PlaneCoordinateAutomorphism S) hn = _
    rw [coordinateChangeFerrers_refl, Category.comp_id]
  · rw [AffineUnionTransform.pairMorphism_snd, Category.id_comp]
    change _ ≫ coordinateChangeFerrers (AlgEquiv.refl : PlaneCoordinateAutomorphism S) hm = _
    rw [coordinateChangeFerrers_refl, Category.comp_id]

private theorem coordinateChangeInputPair_trans (e d : PlaneCoordinateAutomorphism S) :
    coordinateChangeInputPair hn hm e ≫ coordinateChangeInputPair hn hm d =
      coordinateChangeInputPair hn hm (e.trans d) := by
  apply pullback.hom_ext
  · rw [Category.assoc, AffineUnionTransform.pairMorphism_fst,
      AffineUnionTransform.pairMorphism_fst_assoc, AffineUnionTransform.pairMorphism_fst]
    change _ ≫ coordinateChangeFerrers e hn ≫ coordinateChangeFerrers d hn =
      _ ≫ coordinateChangeFerrers (e.trans d) hn
    rw [coordinateChangeFerrers_trans]
  · rw [Category.assoc, AffineUnionTransform.pairMorphism_snd,
      AffineUnionTransform.pairMorphism_snd_assoc, AffineUnionTransform.pairMorphism_snd]
    change _ ≫ coordinateChangeFerrers e hm ≫ coordinateChangeFerrers d hm =
      _ ≫ coordinateChangeFerrers (e.trans d) hm
    rw [coordinateChangeFerrers_trans]

@[simp] theorem coordinateChangeUnionAmbient_refl :
    coordinateChangeUnionAmbient hn hm (AlgEquiv.refl : PlaneCoordinateAutomorphism S) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [AffineUnionTransform.ambientMorphism_fst, Category.id_comp]
    change _ ≫ coordinateChangeInputPair hn hm (AlgEquiv.refl : PlaneCoordinateAutomorphism S) = _
    rw [coordinateChangeInputPair_refl, Category.comp_id]
  · rw [AffineUnionTransform.ambientMorphism_snd, Category.id_comp]
    change _ ≫ coordinateChangeFerrers (AlgEquiv.refl : PlaneCoordinateAutomorphism S) hsum = _
    rw [coordinateChangeFerrers_refl, Category.comp_id]

theorem coordinateChangeUnionAmbient_trans (e d : PlaneCoordinateAutomorphism S) :
    coordinateChangeUnionAmbient hn hm e ≫ coordinateChangeUnionAmbient hn hm d =
      coordinateChangeUnionAmbient hn hm (e.trans d) := by
  apply pullback.hom_ext
  · rw [Category.assoc, AffineUnionTransform.ambientMorphism_fst,
      AffineUnionTransform.ambientMorphism_fst_assoc, AffineUnionTransform.ambientMorphism_fst]
    change _ ≫ coordinateChangeInputPair hn hm e ≫ coordinateChangeInputPair hn hm d =
      _ ≫ coordinateChangeInputPair hn hm (e.trans d)
    rw [coordinateChangeInputPair_trans]
  · rw [Category.assoc, AffineUnionTransform.ambientMorphism_snd,
      AffineUnionTransform.ambientMorphism_snd_assoc, AffineUnionTransform.ambientMorphism_snd]
    change _ ≫ coordinateChangeFerrers e hsum ≫ coordinateChangeFerrers d hsum =
      _ ≫ coordinateChangeFerrers (e.trans d) hsum
    rw [coordinateChangeFerrers_trans]

@[simp] theorem coordinateChangeUnionClosure_refl :
    coordinateChangeUnionClosure hn hm (AlgEquiv.refl : PlaneCoordinateAutomorphism S) = 𝟙 _ := by
  apply (cancel_mono (globalUnionGraphMap S hn hm hsum).imageι).mp
  simp only [coordinateChangeUnionClosure_imageι, coordinateChangeUnionAmbient_refl,
    Category.comp_id, Category.id_comp]

theorem coordinateChangeUnionClosure_trans (e d : PlaneCoordinateAutomorphism S) :
    coordinateChangeUnionClosure hn hm e ≫ coordinateChangeUnionClosure hn hm d =
      coordinateChangeUnionClosure hn hm (e.trans d) := by
  apply (cancel_mono (globalUnionGraphMap S hn hm hsum).imageι).mp
  simp only [Category.assoc, coordinateChangeUnionClosure_imageι,
    coordinateChangeUnionClosure_imageι_assoc, coordinateChangeUnionAmbient_trans]

/-- A polynomial coordinate automorphism induces an automorphism of the union graph closure. -/
def coordinateChangeUnionClosureIso (e : PlaneCoordinateAutomorphism S) :
    globalUnionGraphClosure S hn hm hsum ≅ globalUnionGraphClosure S hn hm hsum where
  hom := coordinateChangeUnionClosure hn hm e
  inv := coordinateChangeUnionClosure hn hm e.symm
  hom_inv_id := by rw [coordinateChangeUnionClosure_trans, AlgEquiv.self_trans_symm,
    coordinateChangeUnionClosure_refl]
  inv_hom_id := by rw [coordinateChangeUnionClosure_trans, AlgEquiv.symm_trans_self,
    coordinateChangeUnionClosure_refl]

variable {A : Type u} [CommRing A] [Algebra S A]
variable (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)
  (H : AffineFamily PlaneVar A (n + m))

/-- The ambient action applies the extended coordinate change to all three families. -/
theorem coordinateChangeUnionAmbient_apply (e : PlaneCoordinateAutomorphism S) :
    familyTripleToFerrers (S := S) hn hm F G H ≫ coordinateChangeUnionAmbient hn hm e =
      familyTripleToFerrers (S := S) hn hm
        (F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e))
        (G.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e))
        (H.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e)) :=
  (coordinateChangeUnionTransform e n m).ambientMorphism_apply hn hm hn hm F G H

/-- The affine triple factors through the scheme-theoretic union graph closure. -/
def FactorsThroughUnionGraph : Prop :=
  ∃ p : Spec (CommRingCat.of A) ⟶ globalUnionGraphClosure S hn hm hsum,
    p ≫ (globalUnionGraphMap S hn hm hsum).imageι = familyTripleToFerrers (S := S) hn hm F G H

/-- Coordinate change preserves factorization through the union graph closure. -/
theorem FactorsThroughUnionGraph.coordinateChange (e : PlaneCoordinateAutomorphism S)
    (h : FactorsThroughUnionGraph (S := S) hn hm F G H) :
    FactorsThroughUnionGraph (S := S) hn hm
      (F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e))
      (G.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e))
      (H.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e)) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p ≫ coordinateChangeUnionClosure hn hm e, ?_⟩
  rw [Category.assoc, coordinateChangeUnionClosure_imageι, ← Category.assoc, hp,
    coordinateChangeUnionAmbient_apply]

/-- Factorization through the union graph closure is preserved and reflected. -/
theorem factorsThroughUnionGraph_coordinateChange_iff (e : PlaneCoordinateAutomorphism S) :
    FactorsThroughUnionGraph (S := S) hn hm
        (F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e))
        (G.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e))
        (H.coordinateChange (PolynomialCoordinateChange.extend (algebraMap S A) e)) ↔
      FactorsThroughUnionGraph (S := S) hn hm F G H := by
  constructor
  · intro h
    simpa only [← PolynomialCoordinateChange.extend_symm, AffineFamily.coordinateChange_symm] using
      h.coordinateChange hn hm _ _ _ e.symm
  · exact FactorsThroughUnionGraph.coordinateChange hn hm F G H e

end UnionGraph

end QtSelection.Geometry.MonomialChart.Atlas
