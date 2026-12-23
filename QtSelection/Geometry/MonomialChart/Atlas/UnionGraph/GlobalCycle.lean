import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.AffineCycle
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.GlobalClosure

/-!
# Conservation of the cycle on the global union graph

The characteristic form of the output is the product of those of the
inputs on the disjoint locus. Equality of the corresponding morphisms
then holds on the scheme-theoretic closure of the graph.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily

universe u

variable (S : Type u) [CommRing S] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

/-- The two characteristic coefficient morphisms on the product of the input schemes. -/
def inputCyclePair :
    inputPair S hn hm ⟶ pullback (cycleCoefficientToBase S n) (cycleCoefficientToBase S m) :=
  pullback.lift (pullback.fst _ _ ≫ ferrersCycleMap S hn)
    (pullback.snd _ _ ≫ ferrersCycleMap S hm) (by
      simp only [Category.assoc, ferrersCycleMap_comp_toBase]
      exact pullback.condition)

@[reassoc (attr := simp)]
theorem inputCyclePair_fst :
    inputCyclePair S hn hm ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ferrersCycleMap S hn :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem inputCyclePair_snd :
    inputCyclePair S hn hm ≫ pullback.snd _ _ = pullback.snd _ _ ≫ ferrersCycleMap S hm :=
  pullback.lift_snd _ _ _

/-- The product of the input characteristic forms as a morphism of schemes. -/
def inputCycleProduct : inputPair S hn hm ⟶ cycleCoefficientSpace S (n + m) :=
  inputCyclePair S hn hm ≫ cycleMultiply S n m

/-- The output on the global disjoint locus has the product of the input cycles. -/
theorem globalUnionToFerrers_comp_ferrersCycleMap (h : 0 < n + m) :
    globalUnionToFerrers S hn hm h ≫ ferrersCycleMap S h =
      (disjointPairOpen S hn hm).ι ≫ inputCycleProduct S hn hm := by
  apply (disjointPairOpenCover S hn hm).hom_ext
  intro i
  change FerrersIndex.{u} n × FerrersIndex.{u} m at i
  let F := firstPairFamily S i.1 i.2
  let G := secondPairFamily S i.1 i.2
  let Q := chartPairInclusion S i.1 i.2 hn hm
  let I := disjointPairChartInclusion S hn hm i
  change I ≫ globalUnionToFerrers S hn hm h ≫ ferrersCycleMap S h =
    I ≫ (disjointPairOpen S hn hm).ι ≫ inputCycleProduct S hn hm
  rw [globalUnionToFerrers_restrict_assoc, disjointPairChartInclusion_comp_assoc]
  change unionToFerrers (S := S) F G h ≫ ferrersCycleMap S h =
    (disjointOpen F G).ι ≫ Q ≫ inputCycleProduct S hn hm
  apply (disjointPrincipalCover F G).hom_ext
  intro r
  change DisjointBasic F G at r
  change disjointPrincipal F G r ≫ unionToFerrers (S := S) F G h ≫ ferrersCycleMap S h =
    disjointPrincipal F G r ≫ (disjointOpen F G).ι ≫ Q ≫ inputCycleProduct S hn hm
  rw [← Category.assoc, unionToFerrers_restrict, disjointPrincipal_comp_assoc]
  let a := IsScalarTower.toAlgHom S (PairRing S i.1 i.2) (Localization.Away r.val)
  let FLocal := F.baseChange a.toRingHom
  let GLocal := G.baseChange a.toRingHom
  let left := familyToFerrers (S := S) hn FLocal ≫ ferrersCycleMap S hn
  let right := familyToFerrers (S := S) hm GLocal ≫ ferrersCycleMap S hm
  have hc : IsCoprime FLocal.ideal GLocal.ideal := baseChange_coprime_on_disjointBasic F G r
  have hBase : left ≫ cycleCoefficientToBase S n = right ≫ cycleCoefficientToBase S m :=
    (familyToFerrers_comp_ferrersCycleMap_over_base hn FLocal).trans
      (familyToFerrers_comp_ferrersCycleMap_over_base hm GLocal).symm
  have hl : principalMap r.val ≫ Q ≫ pullback.fst _ _ ≫ ferrersCycleMap S hn = left := by
    rw [← Category.assoc Q, ← firstPairFamily_toFerrers S _ _ hn hm]
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
      familyToFerrers (S := S) hn F ≫ ferrersCycleMap S hn = left
    rw [← Category.assoc, ← familyToFerrers_natural hn F a]
  have hr : principalMap r.val ≫ Q ≫ pullback.snd _ _ ≫ ferrersCycleMap S hm = right := by
    rw [← Category.assoc Q, ← secondPairFamily_toFerrers S _ _ hn hm]
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
      familyToFerrers (S := S) hm G ≫ ferrersCycleMap S hm = right
    rw [← Category.assoc, ← familyToFerrers_natural hm G a]
  have hPair : principalMap r.val ≫ Q ≫ inputCyclePair S hn hm =
      pullback.lift left right hBase := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, inputCyclePair_fst, pullback.lift_fst] using hl
    · simpa only [Category.assoc, inputCyclePair_snd, pullback.lift_snd] using hr
  have hOutput := familyToFerrers_disjointUnion_comp_ferrersCycleMap hn hm FLocal GLocal hc hBase
  change familyToFerrers (S := S) (Nat.add_pos_left hn m) (FLocal.disjointUnion GLocal hc) ≫
      ferrersCycleMap S (Nat.add_pos_left hn m) =
    principalMap r.val ≫ Q ≫ inputCycleProduct S hn hm
  rw [hOutput, ← hPair, inputCycleProduct]
  simp only [Category.assoc]

end QtSelection.Geometry.MonomialChart.Atlas
