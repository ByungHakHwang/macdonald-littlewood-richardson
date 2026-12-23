import QtSelection.Geometry.Punctual.ProjectiveGraphMatchingSurjection
import QtSelection.Geometry.RowPolynomial.ActualGraphPointQuotient
import QtSelection.Geometry.RowPolynomial.OrderedMatchingBaseChange

/-!
# Ordered fibre surjections at points of the union graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Replication

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 4

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower
  tripleChartOutput_isScalarTower

section ChartPoint

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))
  (hn : 0 < n) (hm : 0 < m) (hsum : 0 < n + m)
  {T : Type u} [CommRing T] [Algebra K T]

local notation "Chart" => TripleChartRing K D E F
local notation "CD" => CoordinateRing K (ferrersWords D)
local notation "CE" => CoordinateRing K (ferrersWords E)
local notation "CF" => CoordinateRing K (ferrersWords F)
local notation "Graph" => globalUnionGraphClosure K hn hm hsum
local notation "j" => (globalUnionGraphMap K hn hm hsum).imageι
local notation "c" => chartTripleInclusion K D E F hn hm hsum
local notation "Q" => Chart ⧸ graphClosureChartIdeal K D E F Chart hn hm hsum

/-- An affine point of the actual union graph gives a surjective ordered
output map to its ordered input product, preserving every labelled coordinate. -/
theorem exists_orderedChartFiberSurjection_of_graphPoint
    [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
    (hSocle : punctualOrderedFiberSocleOne K) (e : TripleChartRing K D E F →ₐ[K] T)
    (z : Spec (CommRingCat.of T) ⟶ Graph)
    (hz : z ≫ j = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ c) :
    let : Algebra CD T := (e.comp hilbertTripleChartLeft).toRingHom.toAlgebra
    let : Algebra CE T := (e.comp hilbertTripleChartRight).toRingHom.toAlgebra
    let : Algebra CF T := (e.comp hilbertTripleChartOutput).toRingHom.toAlgebra
    ∃ g : orderedChartFiberRing K F T →ₐ[T] orderedChartFiberRing K D T ⊗[T] orderedChartFiberRing K E T,
      Function.Surjective g ∧ g.comp (orderedChartFiberEval K F T) = orderedChartInputEval K D E T := by
  let pD : CD →ₐ[K] T := e.comp hilbertTripleChartLeft
  let pE : CE →ₐ[K] T := e.comp hilbertTripleChartRight
  let pF : CF →ₐ[K] T := e.comp hilbertTripleChartOutput
  let : Algebra CD T := pD.toRingHom.toAlgebra
  let : Algebra CE T := pE.toRingHom.toAlgebra
  let : Algebra CF T := pF.toRingHom.toAlgebra
  let q : Q →+* T := Ideal.Quotient.lift _ e.toRingHom (fun a ha ↦
    graphClosureChartIdeal_le_ker_of_graphPoint K D E F hn hm hsum e z hz ha)
  have hOpen : IsOpenImmersion (hilbertChartTriple K D E F Chart hn hm hsum) :=
    (hilbertChartTriple_eq_chartTripleInclusion K D E F hn hm hsum).symm ▸ inferInstanceAs
      (IsOpenImmersion c)
  obtain ⟨f, _, hf⟩ := graphClosureChart_exists_surjective_orderedMap_of_projective_of_socle
    K D E F Chart hn hm hsum hOpen hSocle
  let : Algebra Q T := q.toAlgebra
  let : Algebra CD Q := Ideal.Quotient.algebra CD
  let : Algebra CE Q := Ideal.Quotient.algebra CE
  let : Algebra CF Q := Ideal.Quotient.algebra CF
  let : @IsScalarTower CD Q T Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (R := CD) (S := Q) (A := T) rfl
  let : @IsScalarTower CE Q T Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (R := CE) (S := Q) (A := T) rfl
  let : @IsScalarTower CF Q T Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (R := CF) (S := Q) (A := T) rfl
  obtain ⟨g, hg⟩ := exists_orderedChartMatching_baseChange K D E F Q T f hf
  refine ⟨g, ?_, hg⟩
  intro x
  obtain ⟨r, hr⟩ := orderedChartInputEval_surjective K D E T x
  exact ⟨orderedChartFiberEval K F T r, (DFunLike.congr_fun hg r).trans hr⟩

end ChartPoint

section MonomialPoint

open Algebra.TensorProduct Column MvPolynomial

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
  (T : DiagramTriple) (h : T.output.card = T.left.card + T.right.card)
  (hn : 0 < T.left.card) (hm : 0 < T.right.card)

local notation "sizes" => (show GraphDiagramSizes T.diagram T.left.card T.right.card from ⟨rfl, rfl, h⟩)
local notation "D" => monomialFerrersIndexOfCard T.left rfl
local notation "E" => monomialFerrersIndexOfCard T.right rfl
local notation "F" => monomialFerrersIndexOfCard T.output h
local notation "Graph" => globalUnionGraphClosure K hn hm (Nat.add_pos_left hn T.right.card)
local notation "j" => (globalUnionGraphMap K hn hm (Nat.add_pos_left hn T.right.card)).imageι

/-- At a monomial point on the union graph, the ordered output fibre
surjects to the tensor product of the two ordered input fibres over the
polynomial algebra in the common list of labelled coordinates. -/
theorem exists_monomialOrderedFiberSurjection_of_graphPoint
    [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
    (hSocle : punctualOrderedFiberSocleOne K) (z : Spec (CommRingCat.of K) ⟶ Graph)
    (hz : z ≫ j = globalGraphMonomialPoint K T.diagram hn hm sizes) :
    ∃ g : monomialIsospectralFiberRing K T.output →ₐ[K]
        monomialIsospectralFiberRing K T.left ⊗[K] monomialIsospectralFiberRing K T.right,
      Function.Surjective g ∧
      ∀ (i : OrderedLabel.{u} (T.left.card + T.right.card)) (b : Bool),
        g (monomialIsospectralFiberCoordinate K T.output (Equiv.ulift.symm (Fin.cast h.symm i.down), b)) =
          orderedAppend
            (fun v ↦ monomialIsospectralFiberCoordinate K T.left (v, b) ⊗ₜ[K] (1 : monomialIsospectralFiberRing K T.right))
            (fun v ↦ (1 : monomialIsospectralFiberRing K T.left) ⊗ₜ[K] monomialIsospectralFiberCoordinate K T.right (v, b)) i := by
  let p := monomialTripleChartPoint K T.diagram (sizes)
  have hD : p.comp hilbertTripleChartLeft = monomialChartPointOfCard K T.left rfl := by
    simp only [p, monomialTripleChartPoint, hilbertTripleChartLeft,
      ← AlgHom.comp_assoc, productMap_left]
    rfl
  have hE : p.comp hilbertTripleChartRight = monomialChartPointOfCard K T.right rfl := by
    simp only [p, monomialTripleChartPoint, hilbertTripleChartRight,
      ← AlgHom.comp_assoc, productMap_left, productMap_right]
    rfl
  have hF : p.comp hilbertTripleChartOutput = monomialChartPointOfCard K T.output h := by
    simp only [p, monomialTripleChartPoint, hilbertTripleChartOutput, productMap_right]
    rfl
  have hMap := exists_orderedChartFiberSurjection_of_graphPoint K (D) (E) (F) hn hm
    (Nat.add_pos_left hn T.right.card) hSocle p z
    (hz.trans (monomialTripleChartPoint_factor K T.diagram (sizes) hn hm).symm)
  rw [hD, hE, hF] at hMap
  obtain ⟨f, hf, hCoords⟩ := hMap
  let : Algebra (CoordinateRing K (ferrersWords (D))) K :=
    (monomialChartPointOfCard K T.left rfl).toRingHom.toAlgebra
  let : Algebra (CoordinateRing K (ferrersWords (E))) K :=
    (monomialChartPointOfCard K T.right rfl).toRingHom.toAlgebra
  let : Algebra (CoordinateRing K (ferrersWords (F))) K :=
    (monomialChartPointOfCard K T.output h).toRingHom.toAlgebra
  let eD := monomialIsospectralFiberRingOfCardEquiv K T.left rfl
  let eE := monomialIsospectralFiberRingOfCardEquiv K T.right rfl
  let eF := monomialIsospectralFiberRingOfCardEquiv K T.output h
  let eInput := Algebra.TensorProduct.congr eD eE
  refine ⟨eInput.toAlgHom.comp (f.comp eF.symm.toAlgHom),
    eInput.surjective.comp (hf.comp eF.symm.surjective), ?_⟩
  intro i b
  have hi := DFunLike.congr_fun hCoords (MvPolynomial.X (i, b))
  simp only [AlgHom.comp_apply, orderedChartFiberEval, aeval_X] at hi
  have he := monomialIsospectralFiberRingOfCardEquiv_coordinate K T.output h i b
  change eF (orderedChartFiberCoordinate K (F) K (i, b)) = _ at he
  change eInput (f (eF.symm _)) = _
  rw [← he, AlgEquiv.symm_apply_apply, hi]
  obtain ⟨a, rfl⟩ := (orderedLabelConsecutiveEquiv.{u} T.left.card T.right.card).surjective i
  cases a with
  | inl a =>
    cases b <;> simp [orderedChartInputEval, orderedPointEval, eInput, eD, eE,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      monomialIsospectralFiberRingOfCardEquiv_coordinate]
  | inr a =>
    cases b <;> simp [orderedChartInputEval, orderedPointEval, eInput, eD, eE,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      monomialIsospectralFiberRingOfCardEquiv_coordinate]

end MonomialPoint

end QtSelection.Geometry.Character
