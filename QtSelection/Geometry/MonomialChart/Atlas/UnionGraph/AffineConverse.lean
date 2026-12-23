import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.AffineFamilies
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.ChartRestriction

/-!
# Affine points factoring through the disjoint-union graph

On a fixed pair of Ferrers charts the graph factorization recovers the
comaximality of the input ideals and the ideal of the output family.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Representable
open QuadraticChart (PlaneVar)

universe u

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m}

local notation "SpecR" => Spec (CommRingCat.of R)

/-- A factorization through the global graph over an affine chart pair
recovers the disjoint union of the pulled-back universal families. -/
theorem familyTriplePoint_factor_classifies_pair
    (a : PairRing S D E →ₐ[S] R) (H : AffineFamily PlaneVar R (n + m))
    (q : SpecR ⟶ (disjointPairOpen S hn hm : Scheme))
    (hq : q ≫ globalUnionGraphMap S hn hm h =
      familyTriplePoint (S := S) hn hm h
        ((firstPairFamily S D E).baseChange a.toRingHom)
        ((secondPairFamily S D E).baseChange a.toRingHom) H) :
    IsCoprime ((firstPairFamily S D E).baseChange a.toRingHom).ideal
        ((secondPairFamily S D E).baseChange a.toRingHom).ideal ∧
      H.ideal = ((firstPairFamily S D E).baseChange a.toRingHom).ideal ⊓
        ((secondPairFamily S D E).baseChange a.toRingHom).ideal := by
  let F₀ := firstPairFamily S D E
  let G₀ := secondPairFamily S D E
  let F := F₀.baseChange a.toRingHom
  let G := G₀.baseChange a.toRingHom
  let A := Spec.map (CommRingCat.ofHom (R := PairRing S D E) (S := R) a.toRingHom)
  have hInput : q ≫ (disjointPairOpen S hn hm).ι = familyInputPair (S := S) hn hm F G := by
    simpa only [Category.assoc, globalUnionGraphMap_fst, familyTriplePoint_fst] using
      congrArg (fun p : SpecR ⟶ unionGraphAmbient S hn hm h ↦ p ≫ pullback.fst _ _) hq
  have hPair : familyInputPair (S := S) hn hm F G = A ≫ chartPairInclusion S D E hn hm := by
    apply pullback.hom_ext
    · rw [familyInputPair_fst, Category.assoc, ← firstPairFamily_toFerrers S D E hn hm]
      exact familyToFerrers_natural (S := S) hn F₀ a
    · rw [familyInputPair_snd, Category.assoc, ← secondPairFamily_toFerrers S D E hn hm]
      exact familyToFerrers_natural (S := S) hm G₀ a
  have hp := disjointPairChartInclusion_isPullback S hn hm D E
  let b := hp.lift q A (hInput.trans hPair)
  have hb : b ≫ (chartPairDisjoint S D E).ι = A := hp.lift_snd q A _
  have hbq : b ≫ disjointPairChartInclusion S hn hm (D, E) = q := hp.lift_fst q A _
  let hc := coprime_after_factoring S F₀ G₀ a b hb
  have hOutput : q ≫ globalUnionToFerrers S hn hm h = familyToFerrers (S := S) h H := by
    simpa only [Category.assoc, globalUnionGraphMap_snd, familyTriplePoint_snd] using
      congrArg (fun p : SpecR ⟶ unionGraphAmbient S hn hm h ↦ p ≫ pullback.snd _ _) hq
  have hUnion : H = F.disjointUnion G hc := by
    apply familyToFerrers_injective (S := S) h
    calc
      familyToFerrers (S := S) h H = q ≫ globalUnionToFerrers S hn hm h := hOutput.symm
      _ = b ≫ unionToFerrers (S := S) F₀ G₀ h := by
        rw [← hbq, Category.assoc, globalUnionToFerrers_restrict]
      _ = familyToFerrers (S := S) h (F.disjointUnion G hc) :=
        unionToFerrers_on_affine S F₀ G₀ h a b hb
  exact ⟨hc, congrArg AffineFamily.ideal hUnion⟩

/-- A chart pair presented by two algebra maps has the same converse. -/
theorem familyTriplePoint_factor_classifies_chartMaps
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
    (g : CoordinateRing S (ferrersWords E) →ₐ[S] R)
    (H : AffineFamily PlaneVar R (n + m))
    (q : SpecR ⟶ (disjointPairOpen S hn hm : Scheme))
    (hq : q ≫ globalUnionGraphMap S hn hm h =
      familyTriplePoint (S := S) hn hm h (chartAffineFamily f (by simp))
        (chartAffineFamily g (by simp)) H) :
    IsCoprime (pointOfHom f).toOperators.ideal (pointOfHom g).toOperators.ideal ∧
      H.ideal = (pointOfHom f).toOperators.ideal ⊓ (pointOfHom g).toOperators.ideal := by
  let a : PairRing S D E →ₐ[S] R := Algebra.TensorProduct.productMap f g
  let l : CoordinateRing S (ferrersWords D) →ₐ[S] PairRing S D E :=
    Algebra.TensorProduct.includeLeft
  let r : CoordinateRing S (ferrersWords E) →ₐ[S] PairRing S D E :=
    Algebra.TensorProduct.includeRight
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
  obtain ⟨j, hj⟩ := ferrersWords_hasOne hm E
  have hl : a.comp l = f := AlgHom.ext (Algebra.TensorProduct.productMap_left_apply f g)
  have hr : a.comp r = g := AlgHom.ext (Algebra.TensorProduct.productMap_right_apply f g)
  have hF : (firstPairFamily S D E).baseChange a.toRingHom = chartAffineFamily f (by simp) := by
    have hcomp := chartAffineFamily_comp (S := S) (R := PairRing S D E) (T := R) (n := n)
      a l (by simp) hi
    rw [hl] at hcomp
    exact hcomp.symm
  have hG : (secondPairFamily S D E).baseChange a.toRingHom = chartAffineFamily g (by simp) := by
    have hcomp := chartAffineFamily_comp (S := S) (R := PairRing S D E) (T := R) (n := m)
      a r (by simp) hj
    rw [hr] at hcomp
    exact hcomp.symm
  have hC := familyTriplePoint_factor_classifies_pair hn hm h a H q
    (by simpa only [hF, hG] using hq)
  rw [hF, hG] at hC
  exact hC

/-- The actual global disjoint graph recovers the two input ideals and the
intersection ideal of the output on any three Ferrers chart maps. -/
theorem chartIdeals_of_familyTriplePoint_factor
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
    (g : CoordinateRing S (ferrersWords E) →ₐ[S] R)
    {L : FerrersIndex.{u} (n + m)} (k : CoordinateRing S (ferrersWords L) →ₐ[S] R)
    (q : SpecR ⟶ (disjointPairOpen S hn hm : Scheme))
    (hq : q ≫ globalUnionGraphMap S hn hm h =
      familyTriplePoint (S := S) hn hm h (chartAffineFamily f (by simp))
        (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp))) :
    IsCoprime (pointOfHom f).toOperators.ideal (pointOfHom g).toOperators.ideal ∧
      (pointOfHom k).toOperators.ideal =
        (pointOfHom f).toOperators.ideal ⊓ (pointOfHom g).toOperators.ideal := by
  exact familyTriplePoint_factor_classifies_chartMaps hn hm h f g _ q hq

end QtSelection.Geometry.MonomialChart.Atlas
