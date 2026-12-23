import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartSmoothReduction
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedPoint
import QtSelection.Geometry.MonomialChart.Representable.Reindex

/-!
# The algebra-valued points of compatible nested charts in adapted coordinates
-/

noncomputable section

open scoped TensorProduct Matrix

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable NestedCommutator

universe u

variable (S : Type u) [CommRing S]
variable {n m : ℕ} (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
variable {R T : Type u} [CommRing R] [CommRing T] [Algebra S R] [Algebra S T]

local notation "Pair" => PairRing S D E
local notation "Nested" => nestedChartRing S D E

private def idealAlgHomEquiv {A : Type u} [CommRing A] [Algebra S A] (I : Ideal A) :
    ((A ⧸ I) →ₐ[S] R) ≃ {f : A →ₐ[S] R // I ≤ RingHom.ker f.toRingHom} where
  toFun f :=
    ⟨f.comp (Ideal.Quotient.mkₐ S I), fun x hx ↦ RingHom.mem_ker.mpr (by
      change f (Ideal.Quotient.mk I x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])⟩
  invFun f := Ideal.Quotient.liftₐ I f.val (fun x hx ↦ RingHom.mem_ker.mp (f.prop hx))
  left_inv f := by apply Ideal.Quotient.algHom_ext S; rw [Ideal.Quotient.liftₐ_comp]
  right_inv f := by apply Subtype.ext; exact Ideal.Quotient.liftₐ_comp _ _ _

private def pairHomMatrixEquiv :
    (Pair →ₐ[S] R) ≃ MatrixPoint R (ferrersWords E) × MatrixPoint R (ferrersWords D) where
  toFun f := (pairSecondPoint S D E f, pairFirstPoint S D E f)
  invFun p := Algebra.TensorProduct.productMap (homOfPoint (S := S) p.2) (homOfPoint (S := S) p.1)
  left_inv f := by
    apply Algebra.TensorProduct.ext
    · apply homEquivMatrixPoint.injective
      exact pairFirstPoint_productMap S D E (pairFirstPoint S D E f) (pairSecondPoint S D E f)
    · apply homEquivMatrixPoint.injective
      exact pairSecondPoint_productMap S D E (pairFirstPoint S D E f) (pairSecondPoint S D E f)
  right_inv p := Prod.ext (pairSecondPoint_productMap S D E p.2 p.1)
    (pairFirstPoint_productMap S D E p.2 p.1)

/-- The algebra-valued points of the incidence are exactly the contained pairs
on the two given charts. The containing family is recorded first. -/
abbrev NestedChartMatrixPair (R : Type u) [CommRing R] (D : FerrersIndex.{u} n)
    (E : FerrersIndex.{u} m) :=
  {p : MatrixPoint R (ferrersWords E) × MatrixPoint R (ferrersWords D) //
    p.1.toOperators.ideal ≤ p.2.toOperators.ideal}

set_option maxHeartbeats 1500000 in
/-- The explicit equivalence between incidence ring homomorphisms and nested
pairs of chart matrix points. -/
def nestedChartAlgHomEquivMatrixPair (hn : 0 < n) (hm : 0 < m) :
    (Nested →ₐ[S] R) ≃ NestedChartMatrixPair R D E := by
  let q : (Nested →ₐ[S] R) ≃ {f : Pair →ₐ[S] R // nestedChartIdeal S D E ≤
      RingHom.ker (R := Pair) (S := R) (F := Pair →+* R) f.toRingHom} :=
    @idealAlgHomEquiv S _ R _ _ Pair inferInstance inferInstance (nestedChartIdeal S D E)
  let m : {f : Pair →ₐ[S] R // nestedChartIdeal S D E ≤
      RingHom.ker (R := Pair) (S := R) (F := Pair →+* R) f.toRingHom} ≃ NestedChartMatrixPair R D E :=
    (pairHomMatrixEquiv S D E (R := R)).subtypeEquiv (fun f ↦
      nestedChartIdeal_le_ker_iff_points S D E hn hm f)
  exact q.trans m

theorem nestedChartAlgHomEquivMatrixPair_comp (hn : 0 < n) (hm : 0 < m)
    (f : Nested →ₐ[S] R) (g : R →ₐ[S] T) :
    ((nestedChartAlgHomEquivMatrixPair S D E hn hm) (g.comp f)).val =
      Prod.map (fun P ↦ P.map g.toRingHom) (fun P ↦ P.map g.toRingHom)
        ((nestedChartAlgHomEquivMatrixPair S D E hn hm) f).val := by
  apply Prod.ext
  · change pairSecondPoint S D E ((g.comp f).comp (nestedChartQuotient S D E)) =
      (pairSecondPoint S D E (f.comp (nestedChartQuotient S D E))).map g.toRingHom
    unfold pairSecondPoint
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, pointOfHom_comp, AlgHom.comp_assoc]
  · change pairFirstPoint S D E ((g.comp f).comp (nestedChartQuotient S D E)) =
      (pairFirstPoint S D E (f.comp (nestedChartQuotient S D E))).map g.toRingHom
    unfold pairFirstPoint
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, pointOfHom_comp, AlgHom.comp_assoc]

section Compatible

variable (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin m))
variable (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)

local notation "Words" => ferrersWords E ∘ ix

private theorem largeReindexWords (j : ULift.{u} (Fin m)) :
    Words (ix.symm j) = ferrersWords E j :=
  congrArg (ferrersWords E) (ix.apply_symm_apply j)

include hs in
private theorem smallReindexWords (i : ULift.{u} (Fin n)) :
    (Words ∘ some) ((Equiv.refl _) i) = ferrersWords D i := hs i

private def reindexNestedChartMatrixPair :
    NestedChartMatrixPair R D E ≃ ContainedMatrixPoints R Words :=
  (((MatrixPoint.reindexEquiv ix.symm (largeReindexWords E ix)).prodCongr
    (MatrixPoint.reindexEquiv (Equiv.refl _) (smallReindexWords D E ix hs))).subtypeEquiv fun p ↦ by
      change p.1.toOperators.ideal ≤ p.2.toOperators.ideal ↔
        (p.1.reindex ix.symm (largeReindexWords E ix)).toOperators.ideal ≤
          (p.2.reindex (Equiv.refl _) (smallReindexWords D E ix hs)).toOperators.ideal
      rw [MatrixPoint.reindex_ideal p.1 ix.symm (largeReindexWords E ix),
        MatrixPoint.reindex_ideal p.2 (Equiv.refl _) (smallReindexWords D E ix hs)])

/-- A compatible chart's algebra-valued points are the normalized
adapted commuting matrices. -/
def adaptedNestedChartPointEquiv (hn : 0 < n) (hm : 0 < m) :
    (Nested →ₐ[S] R) ≃ AdaptedNestedPoint R Words :=
  (nestedChartAlgHomEquivMatrixPair S D E hn hm).trans
    ((reindexNestedChartMatrixPair D E ix hs).trans adaptedNestedPointEquiv.symm)

/-- The adapted matrix description is natural in the test algebra. -/
theorem adaptedNestedChartPointEquiv_comp (hn : 0 < n) (hm : 0 < m)
    (f : Nested →ₐ[S] R) (g : R →ₐ[S] T) :
    (adaptedNestedChartPointEquiv S D E ix hs hn hm) (g.comp f) =
      ((adaptedNestedChartPointEquiv S D E ix hs hn hm) f).map g.toRingHom := by
  let A := (adaptedNestedChartPointEquiv S D E ix hs hn hm) f
  let B := (adaptedNestedChartPointEquiv S D E ix hs hn hm) (g.comp f)
  let er := reindexNestedChartMatrixPair (R := R) D E ix hs
  let et := reindexNestedChartMatrixPair (R := T) D E ix hs
  let p := nestedChartAlgHomEquivMatrixPair S D E hn hm f
  let q := nestedChartAlgHomEquivMatrixPair S D E hn hm (g.comp f)
  have hp : adaptedNestedPointEquiv A = er p :=
    adaptedNestedPointEquiv.apply_symm_apply (er p)
  have hq : adaptedNestedPointEquiv B = et q :=
    adaptedNestedPointEquiv.apply_symm_apply (et q)
  have hfg := nestedChartAlgHomEquivMatrixPair_comp S D E hn hm f g
  change q.val = Prod.map (fun P ↦ P.map g.toRingHom) (fun P ↦ P.map g.toRingHom) p.val at hfg
  apply adaptedNestedPointEquiv.injective
  apply Subtype.ext
  change (adaptedNestedPointEquiv B).val = ((A.map g.toRingHom).largerPoint,
    (A.map g.toRingHom).smallerPoint)
  rw [hq, AdaptedNestedPoint.map_largerPoint, AdaptedNestedPoint.map_smallerPoint]
  have hp₁ : A.largerPoint = p.val.1.reindex ix.symm (largeReindexWords E ix) :=
    congrArg (fun t ↦ t.val.1) hp
  have hp₂ : A.smallerPoint = p.val.2.reindex (Equiv.refl _) (smallReindexWords D E ix hs) :=
    congrArg (fun t ↦ t.val.2) hp
  rw [hp₁, hp₂]
  apply Prod.ext
  · change q.val.1.reindex ix.symm (largeReindexWords E ix) =
      (p.val.1.reindex ix.symm (largeReindexWords E ix)).map g.toRingHom
    exact (congrArg (fun x ↦ x.reindex ix.symm (largeReindexWords E ix))
      (congrArg Prod.fst hfg)).trans (MatrixPoint.map_reindex _ _ _ _).symm
  · change q.val.2.reindex (Equiv.refl _) (smallReindexWords D E ix hs) =
      (p.val.2.reindex (Equiv.refl _) (smallReindexWords D E ix hs)).map g.toRingHom
    exact (congrArg (fun x ↦ x.reindex (Equiv.refl _) (smallReindexWords D E ix hs))
      (congrArg Prod.snd hfg)).trans (MatrixPoint.map_reindex _ _ _ _).symm

end Compatible

end QtSelection.Geometry.MonomialChart.Atlas
