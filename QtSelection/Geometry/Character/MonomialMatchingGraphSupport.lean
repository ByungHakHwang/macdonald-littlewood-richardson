import QtSelection.Geometry.Character.ActualSmoothMonomialEuler
import QtSelection.Geometry.Character.QTComplexEmbedding
import QtSelection.Geometry.RowPolynomial.MonomialGraphRowSupport
import QtSelection.Geometry.HamiltonianFlow.MonomialGraphSmoothness

/-!
# Graph support and multiplicity-one smoothness from the actual character
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open Replication MonomialChart.Atlas HamiltonianFlow QtSelection.Macdonald QtSelection.LR.Horn


variable (hSocle : punctualOrderedFiberSocleOne ℂ)

section Support

variable {n m : ℕ} (T : DiagramTriple) (hn : 0 < n) (hm : 0 < m)
variable (h : GraphDiagramSizes T.diagram n m)
variable [Flat (isospectralToHilbert ℂ hn)] [Flat (isospectralToHilbert ℂ hm)]
variable [Flat (isospectralToHilbert ℂ (Nat.add_pos_left hn m))]

local notation "hD" => And.left h
local notation "hE" => And.left (And.right h)
local notation "hL" => And.right (And.right h)
local notation "hsum" => Nat.add_pos_left hn m
local notation "p" => globalGraphMonomialPoint ℂ T.diagram hn hm h
local notation "G" => globalUnionGraphMap ℂ hn hm hsum

include hSocle in
/-- The actual closure of the disjoint-union graph contains the monomial
triple exactly in the Littlewood–Richardson positive cases. -/
theorem monomialGraphMembership_iff_lrCoefficient_pos
    (hCone : RessayreSufficiency (T.left.colLen 0) (T.right.colLen 0)) :
    (p) (IsLocalRing.closedPoint ℂ) ∈ closure (Set.range G) ↔ 0 < LR.coefficient T.left T.right T.output := by
  constructor
  · exact coefficient_pos_of_monomialGraphMembership T.diagram hn hm h hSocle hCone
  · intro hLR
    obtain ⟨z, hz⟩ := exists_graphMonomialPointLift_of_lrCoefficient_pos ℂ T.left T.right T.output
      hD hE hL hn hm qtComplexEmbedding hSocle hLR
    rw [← range_globalUnionGraphClosure ℂ hn hm hsum]
    refine ⟨z (IsLocalRing.closedPoint ℂ), ?_⟩
    exact congrArg (fun g : Spec (CommRingCat.of ℂ) ⟶ _ ↦ g (IsLocalRing.closedPoint ℂ)) hz

end Support

variable (hFlat : ∀ n (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))

include hSocle hFlat in
/-- The character formula supplies the graph membership input of the
Hamiltonian separation induction. -/
theorem monomialGraphContainsLROne_of_character : MonomialGraphContainsLROne := by
  intro T hn hm h hOne
  let : Flat (isospectralToHilbert ℂ hn) := hFlat _ hn
  let : Flat (isospectralToHilbert ℂ hm) := hFlat _ hm
  let : Flat (isospectralToHilbert ℂ (Nat.add_pos_left hn T.right.card)) := hFlat _ _
  exact exists_graphMonomialPointLift_of_lrCoefficient_pos ℂ T.left T.right T.output rfl rfl h hn hm qtComplexEmbedding hSocle
    (hOne.symm ▸ Nat.one_pos)

include hSocle hFlat in
/-- Multiplicity-one smoothness with membership obtained from the actual
monomial matching character. -/
theorem monomialGraphSmooth_of_LROne_of_character
    (hCone : ∀ p q, RessayreSufficiency p q)
    (T : DiagramTriple) (hn : 0 < T.left.card) (hm : 0 < T.right.card)
    (h : T.output.card = T.left.card + T.right.card) (hOne : LR.coefficient T.left T.right T.output = 1) :
    MonomialGraphSmooth T hn hm h :=
  monomialGraphSmooth_of_LROne_of_flat_of_socle hFlat hSocle hCone
    (monomialGraphContainsLROne_of_character hSocle hFlat) T hn hm h hOne

include hSocle hFlat in
/-- Smoothness of the actual monomial graph lift is equivalent to
Littlewood–Richardson multiplicity one for positive input lengths. -/
theorem monomialGraphSmooth_iff_lrCoefficient_eq_one
    (hCone : ∀ p q, RessayreSufficiency p q)
    (T : DiagramTriple) (hn : 0 < T.left.card) (hm : 0 < T.right.card)
    (h : T.output.card = T.left.card + T.right.card) :
    MonomialGraphSmooth T hn hm h ↔ LR.coefficient T.left T.right T.output = 1 := by
  constructor
  · rintro ⟨z, hz, hs⟩
    let : Flat (isospectralToHilbert ℂ hn) := hFlat _ hn
    let : Flat (isospectralToHilbert ℂ hm) := hFlat _ hm
    let : Flat (isospectralToHilbert ℂ (Nat.add_pos_left hn T.right.card)) := hFlat _ _
    obtain ⟨_, _, hLR, _⟩ := stableStructureCoeff_eq_eulerHookProduct_at_actualSmoothMonomial
      ℂ T hn hm ⟨rfl, rfl, h⟩ z qtComplexEmbedding hSocle hz hs
    exact hLR
  · exact monomialGraphSmooth_of_LROne_of_character hSocle hFlat hCone T hn hm h

end QtSelection.Geometry.Character
