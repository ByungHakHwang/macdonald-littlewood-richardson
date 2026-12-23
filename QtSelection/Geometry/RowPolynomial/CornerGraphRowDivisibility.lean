import QtSelection.Geometry.RowPolynomial.AffineGraphRowDivisibility
import QtSelection.Geometry.RowPolynomial.CornerBound

/-!
# Horn row divisibilities on actual corner tangent lifts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open Character MonomialChart MonomialChart.Atlas MonomialChart.Representable MonomialTangent
  Replication Algebra.TensorProduct QtSelection.DualPolynomial

universe u

set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

variable (K : Type u) [Field K]

private theorem cornerChart_natDegree (μ : YoungDiagram) (v : lowerSector K μ 1 0) (i : ℕ) :
    ((cornerChart μ v).polynomial i).natDegree = μ.rowLen i :=
  natDegree_eq_of_reduction ((cornerChart μ v).monic i) (cornerChart_map_dualResidue μ v i)

private theorem cornerChart_degreeDiagram (μ : YoungDiagram) (v : lowerSector K μ 1 0) :
    (cornerChart μ v).degreeDiagram = μ := by
  apply YoungDiagram.rowLen_injective
  ext i
  rw [rowLen_degreeDiagram, cornerChart_natDegree]

private theorem cornerChart_length (μ : YoungDiagram) (v : lowerSector K μ 1 0) {n : ℕ}
    (hn : μ.card = n) : (cornerChart μ v).length = n := by
  rw [← card_degreeDiagram, cornerChart_degreeDiagram, hn]

private theorem cornerChart_namedFamily_eq (μ : YoungDiagram) (v : lowerSector K μ 1 0)
    {n : ℕ} (hn : μ.card = n) :
    (cornerChart μ v).namedFamily (cornerChart_length K μ v hn) =
      (hn ▸ namedTangentAffineFamily K μ v.val : AffineFamily _ (DualNumber K) n) := by
  subst n
  apply AffineFamily.ext
  rw [namedTangentAffineFamily_ideal]
  change (cornerChart μ v).planeIdeal.map _ = _
  suffices h : (cornerChart μ v).planeIdeal = (tangentAffineFamily K μ v.val).ideal by rw [h]
  let e := polynomialDualEquiv (σ := Fin 2) (K := K)
  have he : (cornerChart μ v).planeIdeal.map e.toRingHom =
      (tangentAffineFamily K μ v.val).ideal.map e.toRingHom := by
    change (cornerChart μ v).tangentPlaneIdeal =
      (tangentAffineFamily K μ v.val).ideal.map splitDualCoefficients
    rw [tangentAffineFamily_splitIdeal, ← tangentHom_cornerChart μ v, tangentHom,
      idealOfHom_homOfLift]
  have he' := congrArg (Ideal.map e.symm.toRingHom) he
  exact (Ideal.map_of_equiv e).symm.trans (he'.trans (Ideal.map_of_equiv e))

private theorem cornerChart_hasMonomialBasis (μ : YoungDiagram) (v : lowerSector K μ 1 0)
    {n : ℕ} (hn : μ.card = n) :
    HasMonomialBasis (ferrersWords (monomialFerrersIndexOfCard μ hn : FerrersIndex.{u} n))
      (cornerChart μ v).namedIdeal := by
  have hIndex : (cornerChart μ v).rowFerrersIndex (cornerChart_length K μ v hn) =
      (monomialFerrersIndexOfCard μ hn : FerrersIndex.{u} n) := by
    apply ULift.ext
    apply Subtype.ext
    exact cornerChart_degreeDiagram K μ v
  rw [← hIndex]
  exact (cornerChart μ v).hasMonomialBasis_namedFamily (cornerChart_length K μ v hn)

private def cornerChartPoint (μ : YoungDiagram) (v : lowerSector K μ 1 0)
    {n : ℕ} (hn : μ.card = n) :
    CoordinateRing K (ferrersWords (monomialFerrersIndexOfCard μ hn : FerrersIndex.{u} n)) →ₐ[K] DualNumber K :=
  basisChartPoint ((cornerChart μ v).namedFamily (cornerChart_length K μ v hn))
    (monomialFerrersIndexOfCard μ hn) (cornerChart_hasMonomialBasis K μ v hn)

private theorem cornerChartPoint_ideal (μ : YoungDiagram) (v : lowerSector K μ 1 0)
    {n : ℕ} (hn : μ.card = n) :
    (homEquivChartIdeal (cornerChartPoint K μ v hn)).val = (cornerChart μ v).namedIdeal :=
  basisChartPoint_ideal _ _ _

private theorem cornerChartPoint_family (μ : YoungDiagram) (v : lowerSector K μ 1 0)
    {n : ℕ} (hn : μ.card = n) :
    chartAffineFamily (cornerChartPoint K μ v hn) (by simp) =
      (hn ▸ namedTangentAffineFamily K μ v.val : AffineFamily _ (DualNumber K) n) := by
  rw [← cornerChart_namedFamily_eq K μ v hn]
  apply AffineFamily.ext
  exact cornerChartPoint_ideal K μ v hn

/-- Regard the three corner tangent maps as one ambient diagram tangent. -/
def cornerTripleFamily (T : DiagramTriple) : CornerTriple K T →ₗ[K] DiagramTangentFamily K T.diagram :=
  LinearMap.pi fun j ↦
    match j with
    | .left => (lowerSector K T.left 1 0).subtype.comp (LinearMap.fst _ _ _)
    | .right => (lowerSector K T.right 1 0).subtype.comp ((LinearMap.fst _ _ _).comp
        (LinearMap.snd _ _ _))
    | .output => (lowerSector K T.output 1 0).subtype.comp ((LinearMap.snd _ _ _).comp
        (LinearMap.snd _ _ _))

variable [CharZero K] [IsAlgClosed K]

/-- The three canonical corner row deformations satisfy all the Horn
divisibilities when their ambient deformation lifts to the actual graph. -/
theorem cornerChart_hornDivisibilities_of_graphTangentLift
    (T : DiagramTriple) (hn : 0 < T.left.card) (hm : 0 < T.right.card)
    (hs : T.output.card = T.left.card + T.right.card)
    [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
    [Flat (isospectralToHilbert K (Nat.add_pos_left hn T.right.card))]
    (hSocle : punctualOrderedFiberSocleOne K) (v : CornerTriple K T)
    (hv : GlobalGraphTangentLifts K T.diagram hn hm ⟨rfl, rfl, hs⟩
      (cornerTripleFamily K T v)) :
    AffineHornRowDivisibilities (cornerChart T.left v.1) (cornerChart T.right v.2.1)
      (cornerChart T.output v.2.2) := by
  let h := Nat.add_pos_left hn T.right.card
  let D : FerrersIndex.{u} T.left.card := monomialFerrersIndexOfCard T.left rfl
  let E : FerrersIndex.{u} T.right.card := monomialFerrersIndexOfCard T.right rfl
  let F : FerrersIndex.{u} (T.left.card + T.right.card) := monomialFerrersIndexOfCard T.output hs
  let l := cornerChartPoint K T.left v.1 (n := T.left.card) rfl
  let r := cornerChartPoint K T.right v.2.1 (n := T.right.card) rfl
  let o := cornerChartPoint K T.output v.2.2 hs
  let lr := Algebra.TensorProduct.lift l r (fun _ _ ↦ Commute.all _ _)
  let p : TripleChartRing K D E F →ₐ[K] DualNumber K :=
    Algebra.TensorProduct.lift lr o (fun _ _ ↦ Commute.all _ _)
  have hpLR : p.comp includeLeft = lr := lift_comp_includeLeft lr o (fun _ _ ↦ Commute.all _ _)
  have hpL : p.comp (tripleChartLeftFactor K D E F) = l := by
    change p.comp (includeLeft.comp includeLeft) = l
    rw [← AlgHom.comp_assoc, hpLR]
    exact lift_comp_includeLeft l r (fun _ _ ↦ Commute.all _ _)
  have hpR : p.comp (tripleChartMiddleFactor K D E F) = r := by
    change p.comp (includeLeft.comp includeRight) = r
    rw [← AlgHom.comp_assoc, hpLR]
    exact lift_comp_includeRight l r (fun _ _ ↦ Commute.all _ _)
  have hpO : p.comp (tripleChartOutputFactor K D E F) = o :=
    lift_comp_includeRight lr o (fun _ _ ↦ Commute.all _ _)
  obtain ⟨z, hz⟩ := hv
  have hpGraph : z ≫ (globalUnionGraphMap K hn hm h).imageι =
      Spec.map (CommRingCat.ofHom p.toRingHom) ≫ chartTripleInclusion K D E F hn hm h := by
    rw [hz, specMap_chartTripleInclusion]
    change _ = familyTriplePoint hn hm h
      (chartAffineFamily (p.comp (tripleChartLeftFactor K D E F)) (by simp))
      (chartAffineFamily (p.comp (tripleChartMiddleFactor K D E F)) (by simp))
      (chartAffineFamily (p.comp (tripleChartOutputFactor K D E F)) (by simp))
    rw [hpL, hpR, hpO, familyTriplePoint_eq_familyTripleToFerrers]
    rw [cornerChartPoint_family, cornerChartPoint_family, cornerChartPoint_family]
    rfl
  apply affineHornRowDivisibilities_of_graphPoint K D E F (DualNumber K) hn hm h hSocle p z hpGraph
  · exact cornerChart_natDegree K T.left v.1
  · exact cornerChart_natDegree K T.right v.2.1
  · exact cornerChart_natDegree K T.output v.2.2
  · rw [hpL, cornerChartPoint_ideal]
  · rw [hpR, cornerChartPoint_ideal]
  · rw [hpO, cornerChartPoint_ideal]

end QtSelection.Geometry.RowPolynomials
