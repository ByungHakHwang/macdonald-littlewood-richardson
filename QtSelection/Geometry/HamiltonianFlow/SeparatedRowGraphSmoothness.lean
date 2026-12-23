import QtSelection.Geometry.HamiltonianFlow.FiniteUnionGraphSmoothness
import QtSelection.Geometry.HamiltonianFlow.UnionGraphRowInduction
import QtSelection.Geometry.RowPolynomial.Shifted

/-!
# Smoothness of a separated row point from its local monomial factors
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas RowPolynomials
open QuadraticChart (PlaneVar)


private theorem namedIdeal_eq_finsetInf_atCentre {height : ℕ}
    (D : RowPolynomials ℂ height) {s : Finset ℂ} (hs : D.centres ⊆ s) :
    D.namedIdeal = s.inf (fun a ↦ (atCentre ℂ a (D.localShape a)).namedIdeal) := by
  let e := namedPlaneEquiv ℂ
  have hMap (I : Ideal (MvPolynomial (Fin 2) ℂ)) :
      I.map e.toRingHom = I.comap e.symm.toRingHom := Ideal.map_symm e.symm.toRingEquiv
  unfold namedIdeal
  rw [D.planeIdeal_eq_iInf_translatedLocal hs (fun i ↦ IsAlgClosed.splits _)]
  change (⨅ a : s, (D.translatedLocal a.val).planeIdeal).map e.toRingHom =
    s.inf (fun a ↦ (atCentre ℂ a (D.localShape a)).planeIdeal.map e.toRingHom)
  simp_rw [hMap, Ideal.comap_iInf, Finset.inf_eq_iInf, iInf_subtype]
  congr 1

/-- The three individual families of a local monomial triple placed at a
common horizontal centre. -/
abbrev shiftedGraphFamilies (T : DiagramTriple) (a : ℂ)
    (h : T.output.card = T.left.card + T.right.card) :
    ∀ i, AffineFamily PlaneVar ℂ (unionGraphLengths T.left.card T.right.card i) :=
  unionGraphFamilies
    ((atCentre ℂ a T.left).namedFamily (length_atCentre ℂ a T.left))
    ((atCentre ℂ a T.right).namedFamily (length_atCentre ℂ a T.right))
    ((atCentre ℂ a T.output).namedFamily ((length_atCentre ℂ a T.output).trans h))

namespace SeparatedRowTriple

variable {T : DiagramTriple} (S : SeparatedRowTriple T)

/-- The length of the left row chart is the size of its diagram. -/
theorem lengthLeft : S.left.length = T.left.card :=
  S.left.card_degreeDiagram.symm.trans (congrArg YoungDiagram.card S.degreesLeft)

/-- The length of the right row chart is the size of its diagram. -/
theorem lengthRight : S.right.length = T.right.card :=
  S.right.card_degreeDiagram.symm.trans (congrArg YoungDiagram.card S.degreesRight)

/-- The length of the output row chart is the size of its diagram. -/
theorem lengthOutput : S.output.length = T.output.card :=
  S.output.card_degreeDiagram.symm.trans (congrArg YoungDiagram.card S.degreesOutput)

/-- The actual separated row point is smooth in the union-graph closure
if the shifted monomial factors at its individual centres are smooth. -/
theorem exists_smooth_graphPoint_of_shiftedFactors (h : T.output.card = T.left.card + T.right.card)
    (hLocal : ∀ a ∈ S.centres,
      let U := S.localTriple a
      ∃ p : Spec (CommRingCat.of ℂ) ⟶ (hilbertUnionGraphMap ℂ U.left.card U.right.card).image,
        p (default : PrimeSpectrum ℂ) ∈
          (hilbertUnionGraphClosureToBase ℂ U.left.card U.right.card).smoothLocus ∧
        ∀ i, p ≫ (hilbertUnionGraphMap ℂ U.left.card U.right.card).imageι ≫
          tripleProjection (hilbertFactors ℂ (unionGraphLengths U.left.card U.right.card)) i =
          familyToHilbert ℂ (shiftedGraphFamilies U a (S.localSizes a) i)) :
    ∃ p : Spec (CommRingCat.of ℂ) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image,
      p (default : PrimeSpectrum ℂ) ∈ (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card).smoothLocus ∧
      p ≫ (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι =
        hilbertFamilyTriple ℂ (S.left.namedFamily S.lengthLeft) (S.right.namedFamily S.lengthRight)
          (S.output.namedFamily (S.lengthOutput.trans h)) := by
  classical
  let n (a : ℂ) := (S.localTriple a).left.card
  let m (a : ℂ) := (S.localTriple a).right.card
  let F (a : ℂ) := shiftedGraphFamilies (S.localTriple a) a (S.localSizes a)
  have hLeft : S.left.centres ⊆ S.centres := fun _ ha ↦
    (mem_tripleCentres _).mpr (Or.inl ha)
  have hRight : S.right.centres ⊆ S.centres := fun _ ha ↦
    (mem_tripleCentres _).mpr (Or.inr (Or.inl ha))
  have hOutput : S.output.centres ⊆ S.centres := fun _ ha ↦
    (mem_tripleCentres _).mpr (Or.inr (Or.inr ha))
  have hN : S.centres.sum n = S.left.length :=
    S.left.sum_card_localShape_eq_length hLeft (fun i ↦ IsAlgClosed.splits _)
  have hM : S.centres.sum m = S.right.length :=
    S.right.sum_card_localShape_eq_length hRight (fun i ↦ IsAlgClosed.splits _)
  have hc (a : ℂ) (_ : a ∈ S.centres) (b : ℂ) (_ : b ∈ S.centres) (hab : a ≠ b)
      (i j : Fin 3) : IsCoprime (F a i).ideal (F b j).ideal := by
    fin_cases i <;> fin_cases j <;>
      exact coprime_namedFamily_atCentre ℂ a b _ _ (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
  obtain ⟨G, z, hSmooth, hG⟩ := exists_smooth_hilbertUnionGraphClosure_of_finset_affine_points ℂ
    S.centres n m F hc hLocal
  let Goal (l r : ℕ) : Prop :=
    ∀ (hl : S.left.length = l) (hr : S.right.length = r) (ho : S.output.length = l + r),
      ∃ p : Spec (CommRingCat.of ℂ) ⟶ (hilbertUnionGraphMap ℂ l r).image,
        p (default : PrimeSpectrum ℂ) ∈ (hilbertUnionGraphClosureToBase ℂ l r).smoothLocus ∧
        p ≫ (hilbertUnionGraphMap ℂ l r).imageι =
          hilbertFamilyTriple ℂ (S.left.namedFamily hl) (S.right.namedFamily hr) (S.output.namedFamily ho)
  have hGoal : Goal (S.centres.sum n) (S.centres.sum m) := by
    intro hl hr ho
    refine ⟨z, hSmooth, ?_⟩
    apply tripleProduct_hom_ext (hilbertFactors ℂ _)
    intro i
    rw [Category.assoc, (hG i).2, hilbertFamilyTriple_comp_projection]
    apply congrArg (familyToHilbert ℂ)
    apply AffineFamily.ext
    rw [(hG i).1]
    fin_cases i
    · exact (namedIdeal_eq_finsetInf_atCentre S.left hLeft).symm
    · exact (namedIdeal_eq_finsetInf_atCentre S.right hRight).symm
    · exact (namedIdeal_eq_finsetInf_atCentre S.output hOutput).symm
  rw [hN.trans S.lengthLeft, hM.trans S.lengthRight] at hGoal
  exact hGoal S.lengthLeft S.lengthRight (S.lengthOutput.trans h)

end SeparatedRowTriple

end QtSelection.Geometry.HamiltonianFlow
