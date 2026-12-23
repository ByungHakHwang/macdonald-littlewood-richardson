import QtSelection.Geometry.HamiltonianFlow.MonomialGraphCornerVelocity
import QtSelection.Geometry.HamiltonianFlow.MonomialGraphSeparationHorn
import QtSelection.Geometry.HamiltonianFlow.MonomialGraphTangentSpace
import QtSelection.Geometry.HamiltonianFlow.UnionGraphOrientedInduction

/-!
# Separation and induction from bounds on the actual corner tangent spaces
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart MonomialChart.Atlas MonomialTangent Replication
open QtSelection.LR.Horn

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 1024

variable (T : DiagramTriple) (hL : 0 < T.left.card) (hR : 0 < T.right.card)
variable (h : T.output.card = T.left.card + T.right.card)

/-- The size data of the three monomial ideals. -/
private abbrev graphSizes : GraphDiagramSizes T.diagram T.left.card T.right.card :=
  ⟨rfl, rfl, h⟩

local notation "hs" => graphSizes T h
local notation "hsum" => Nat.add_pos_left hL T.right.card
local notation "D" => monomialFerrersIndexOfCard T.left (And.left hs)
local notation "E" => monomialFerrersIndexOfCard T.right (And.left (And.right hs))
local notation "F" => monomialFerrersIndexOfCard T.output (And.right (And.right hs))
local notation "Y" => globalUnionGraphClosure ℂ hL hR hsum
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap ℂ hL hR hsum)
local notation "V₀" => DiagramTangentFamily ℂ T.diagram
local notation "L₀" => tangentFamilySector ℂ T.diagram (-1) 0
local notation "U₀" => tangentFamilySector ℂ T.diagram 0 (-1)

/-- At an actual graph point, a codimension of at least two in the upper
corner gives the separation step needed by the strong induction. -/
theorem monomialSeparationStep_of_cornerCodim
    [Flat (isospectralToHilbert ℂ hL)] [Flat (isospectralToHilbert ℂ hR)]
    [Flat (isospectralToHilbert ℂ hsum)] (hSocle : punctualOrderedFiberSocleOne ℂ)
    (hCone : RessayreSufficiency (T.left.colLen 0) (T.right.colLen 0))
    (z : Spec (CommRingCat.of ℂ) ⟶ Y)
    (hz : z ≫ j = globalGraphMonomialPoint ℂ T.diagram hL hR hs)
    (hDim : ∀ V : Submodule ℂ V₀,
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts ℂ T.diagram hL hR hs φ) →
        Module.finrank ℂ (U₀ ⊓ V : Submodule ℂ V₀) + 1 < Module.finrank ℂ L₀) :
    MonomialSeparationStep T hL hR h := by
  obtain ⟨I, b, e, hOpen, hBase, hComp, hPoint, hEval, hStable⟩ :=
    exists_affineChart_at_monomialGraphPoint ℂ T.diagram hL hR hs z hz
  let : IsOpenImmersion b := hOpen
  have he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b ≫ j =
      globalGraphMonomialPoint ℂ T.diagram hL hR hs := by
    rw [← Category.assoc, hPoint, hz]
  have hTorus (s t : ℂˣ) :
      (e.comp (Ideal.Quotient.mkₐ ℂ I)).comp (tripleChartScale ℂ D E F s t).toAlgHom =
        e.comp (Ideal.Quotient.mkₐ ℂ I) :=
    hEval.symm ▸ monomialTripleChartPoint_comp_tripleChartScale ℂ T.diagram hs s t
  have hFixed : YFixedGraphPoint D E F e :=
    fun t a => AlgHom.congr_fun (hTorus 1 t) a
  obtain ⟨⟨k, col⟩, hCell⟩ := Finset.card_pos.mp (show 0 < T.left.cells.card from hL)
  have hRow : 0 < T.left.rowLen 0 :=
    YoungDiagram.mem_iff_lt_rowLen.mp
      (T.left.up_left_mem (Nat.zero_le k) (Nat.zero_le col) hCell)
  let i : TripleFerrersRowIndex D E F := Sum.inl ⟨0, YoungDiagram.rowLen_pos_iff.mp hRow⟩
  have hi : 0 < tripleFerrersRowDegree D E F i := hRow
  obtain ⟨V, hV⟩ := exists_monomialGraphTangentSubmodule ℂ T.diagram hL hR hs z hz
  obtain ⟨v, hvFixed, hvOrth, hvTrans⟩ :=
    exists_monomialGraphHamiltonianVelocity_of_cornerCodim T.diagram D E F hL hR hs
      I b hBase hComp e he hTorus (by
        funext r
        cases r <;> rfl) i hi V hV (hDim V hV)
  exact monomialSeparationStep_of_chartVelocity_of_flat_of_socle T hL hR h hSocle hCone
    I b hBase hComp (hStable 1) e hFixed hEval i hi v hvFixed hvOrth hvTrans

end QtSelection.Geometry.HamiltonianFlow
