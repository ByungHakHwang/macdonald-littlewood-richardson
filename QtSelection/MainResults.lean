import QtSelection.Geometry.Character.GraphClosureEmptyOriginalMonomialPoint
import QtSelection.Geometry.Character.GraphClosureEmptyOriginalPointEuler
import QtSelection.Geometry.Character.GraphClosureGlobalSignDeterminantTensorIso
import QtSelection.Geometry.Character.HaimanFlatSocle
import QtSelection.Geometry.Character.MonomialGraphOrderedSurjection
import QtSelection.Geometry.Character.MonomialPolynomialTorEulerCompatibility
import QtSelection.Geometry.Replication.ConditionalExponents
import QtSelection.Geometry.Replication.GlobalMonomialTangentRank
import QtSelection.Jack.IntegralHooks
import QtSelection.Macdonald.HookOpenUnitSquare
import QtSelection.Macdonald.IntegralHooks
import QtSelection.Macdonald.Pieri.HorizontalFormula

/-!
# Macdonald hook products and graph geometry

A triple of diagrams, or its structure constant, is called LR-one if its Littlewood–Richardson
coefficient is one.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.MainResults

open Geometry.Canonical Geometry.Character Geometry.Column Geometry.MonomialChart.Atlas Geometry.Replication
open LR.Horn _root_.QtSelection.Macdonald

private theorem isospectralFlatComplex : ∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert ℂ hn) :=
  (isospectralFlat_and_punctualSocle ℂ).1

private theorem punctualSocleComplex : punctualOrderedFiberSocleOne ℂ :=
  (isospectralFlat_and_punctualSocle ℂ).2

/-- The actual sign summand of the ordered matching direct image is the
input sign sheaf tensored with the structure sheaf of the union graph. -/
theorem unionGraphOrderedSignComparison {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    let h := Nat.add_pos_left hn m
    let j := (globalUnionGraphMap ℂ hn hm h).imageι
    let A := graphOrderedInputSignSheaf ℂ hn hm h
    ∃ e : schemeModuleTensor (schemeClosedStructureModule j) A ≅ graphOrderedMatchingSignSheaf ℂ hn hm h,
      schemeModuleClosedTensorQuotient j A ≫ e.hom = graphOrderedSignRestriction ℂ hn hm h := by
  let h := Nat.add_pos_left hn m
  let : Flat (isospectralToHilbert ℂ hn) := isospectralFlatComplex n hn
  let : Flat (isospectralToHilbert ℂ hm) := isospectralFlatComplex m hm
  let : Flat (isospectralToHilbert ℂ h) := isospectralFlatComplex (n + m) h
  exact exists_graphOrderedMatchingSignSheafIso_of_flat_of_socle ℂ hn hm h punctualSocleComplex

/-- Multiplication identifies the two tautological determinant lines pulled
back from the inputs with the actual input sign line. -/
def unionGraphInputDeterminantIso (k l : ℕ) :
    let hn := Nat.succ_pos k
    let hm := Nat.succ_pos l
    let h := Nat.add_pos_left hn (l + 1)
    graphOrderedInputExternalDeterminantLine ℂ k l ≅ graphOrderedInputSignSheaf ℂ hn hm h := by
  let : Flat (isospectralToHilbert ℂ (Nat.succ_pos k)) := isospectralFlatComplex (k + 1) (Nat.succ_pos k)
  let : Flat (isospectralToHilbert ℂ (Nat.succ_pos l)) := isospectralFlatComplex (l + 1) (Nat.succ_pos l)
  exact graphOrderedInputExternalDeterminantIso_of_flat_of_socle ℂ k l punctualSocleComplex

/-- The actual matching sign sheaf is the graph structure sheaf tensored
with the two input determinant lines, compatibly with sign restriction. -/
theorem unionGraphOrderedDeterminantComparison (k l : ℕ) :
    let hn := Nat.succ_pos k
    let hm := Nat.succ_pos l
    let h := Nat.add_pos_left hn (l + 1)
    let j := (globalUnionGraphMap ℂ hn hm h).imageι
    let A := graphOrderedInputExternalDeterminantLine ℂ k l
    ∃ e : schemeModuleTensor (schemeClosedStructureModule j) A ≅ graphOrderedMatchingSignSheaf ℂ hn hm h,
      schemeModuleClosedTensorQuotient j A ≫ e.hom =
        (unionGraphInputDeterminantIso k l).hom ≫ graphOrderedSignRestriction ℂ hn hm h := by
  let : Flat (isospectralToHilbert ℂ (Nat.succ_pos k)) := isospectralFlatComplex (k + 1) (Nat.succ_pos k)
  let : Flat (isospectralToHilbert ℂ (Nat.succ_pos l)) := isospectralFlatComplex (l + 1) (Nat.succ_pos l)
  let h := Nat.add_pos_left (Nat.succ_pos k) (l + 1)
  let : Flat (isospectralToHilbert ℂ h) := isospectralFlatComplex (k + 1 + (l + 1)) h
  exact exists_graphOrderedMatchingSignSheafDeterminantIso_of_flat_of_socle ℂ k l punctualSocleComplex

/-- With an empty left input, restriction to the actual union graph gives
the signed ordered matching on the original Hilbert triple. -/
theorem leftEmptyUnionGraphOrderedSignComparison {n : ℕ} (hn : 0 < n) :
    let j := (emptyLeftNativeGraphAmbientIso ℂ hn).hom
    let G := (hilbertUnionGraphMap ℂ 0 n).imageι
    let A := (emptyInputOrderedInputSignSheaf ℂ hn).restrict j
    let m := emptyLeftOrderedNativeMatchingIso ℂ hn
    ∃ e : schemeModuleTensor (schemeClosedStructureModule G) A ≅
        (emptyInputMatchingSignSheafViaIso ℂ hn m).restrict j,
      schemeModuleClosedTensorQuotient G A ≫ e.hom =
        (Scheme.Modules.restrictFunctor j).map (emptyInputMatchingSignRestrictionViaIso ℂ hn m) := by
  let : Flat (isospectralToHilbert ℂ hn) := isospectralFlatComplex n hn
  dsimp only
  apply exists_emptyLeftOriginalAmbientGraphSignIso_of_flat_of_socle ℂ hn punctualSocleComplex

set_option maxHeartbeats 1000000 in
/-- With an empty right input, restriction to the actual union graph gives
the signed ordered matching on the original Hilbert triple. -/
theorem rightEmptyUnionGraphOrderedSignComparison {n : ℕ} (hn : 0 < n) :
    let j := (emptyRightNativeGraphAmbientIso ℂ hn).hom
    let G := (hilbertUnionGraphMap ℂ n 0).imageι
    let A := (emptyInputOrderedInputSignSheaf ℂ hn).restrict j
    let m := emptyRightOrderedNativeMatchingIso ℂ hn
    ∃ e : schemeModuleTensor (schemeClosedStructureModule G) A ≅
        (emptyInputMatchingSignSheafViaIso ℂ hn m).restrict j,
      schemeModuleClosedTensorQuotient G A ≫ e.hom =
        (Scheme.Modules.restrictFunctor j).map (emptyInputMatchingSignRestrictionViaIso ℂ hn m) := by
  let : Flat (isospectralToHilbert ℂ hn) := isospectralFlatComplex n hn
  dsimp only
  have hCompare := exists_emptyRightOriginalAmbientGraphSignIso_of_flat_of_socle ℂ hn punctualSocleComplex
  dsimp only [Nat.add_zero] at hCompare
  exact hCompare

/-- With both inputs empty, the signed matching comparison is the unit
tensor quotient on the original Hilbert triple. -/
theorem bothEmptyUnionGraphOrderedSignComparison :
    let G := (hilbertUnionGraphMap ℂ 0 0).imageι
    let A := emptyBothOrderedInputSignSheaf ℂ
    ∃ e : schemeModuleTensor (schemeClosedStructureModule G) A ≅ emptyBothMatchingSignSheaf ℂ,
      schemeModuleClosedTensorQuotient G A ≫ e.hom = emptyBothOrderedSignRestriction ℂ :=
  exists_emptyBothOrderedMatchingSignSheafIso ℂ

/-- The polynomial Tor character formula for all input lengths, including
either input empty and the length-zero triple. -/
theorem orderedPolynomialTorCharacterAllLengths {n m : ℕ} (D E L : YoungDiagram)
    (hD : D.card = n) (hE : E.card = m) (hL : L.card = n + m) (ev : QTField →+* ℂ) :
    let q := Units.map (RingHom.toMonoidHom ev) (Units.mk0 qParameter qParameter_ne_zero)
    let t := Units.map (RingHom.toMonoidHom ev) (Units.mk0 tParameter tParameter_ne_zero)
    let size := D.card + E.card
    monomialPolynomialTorEulerTraceAllLengths ℂ D E L hD hE hL q t⁻¹ =
      ev ((-1 : QTField) ^ size * (tParameter⁻¹) ^
        (size + diagramNStatistic D + diagramNStatistic E + diagramNStatistic L) *
        diagramLowerProduct D * diagramLowerProduct E * diagramUpperProduct L * stableStructureCoeff D E L) :=
  monomialPolynomialTorEulerTraceAllLengths_eq_mapped_structureCoeff ℂ D E L hD hE hL ev
    (isospectralFlatComplex _) (isospectralFlatComplex _) (isospectralFlatComplex _)

/-- The alternating block-sign trace on polynomial Tor gives the
stable Macdonald coefficient with the diagram hook factors. -/
theorem orderedPolynomialTorCharacter {n m : ℕ} (D E L : YoungDiagram)
    (hD : D.card = n) (hE : E.card = m) (hL : L.card = n + m) (hn : 0 < n) (hm : 0 < m)
    (ev : QTField →+* ℂ) :
    let q := Units.map (RingHom.toMonoidHom ev) (Units.mk0 qParameter qParameter_ne_zero)
    let t := Units.map (RingHom.toMonoidHom ev) (Units.mk0 tParameter tParameter_ne_zero)
    let size := D.card + E.card
    monomialPolynomialTorEulerTrace ℂ D E L hD hE hL hn hm q t⁻¹ =
      ev ((-1 : QTField) ^ size * (tParameter⁻¹) ^
        (size + diagramNStatistic D + diagramNStatistic E + diagramNStatistic L) *
        diagramLowerProduct D * diagramLowerProduct E * diagramUpperProduct L * stableStructureCoeff D E L) :=
  orderedPolynomialTorCharacterAllLengths D E L hD hE hL ev

/-- The actual derived graph sign character for the two empty inputs. -/
theorem bothEmptyGraphDerivedCharacter (p : Spec (CommRingCat.of ℂ) ⟶ hilbertTriple ℂ 0 0 0)
    (r : ℕ) (q t : ℂˣ) :
    let A := schemeModuleTensor (schemeClosedStructureModule (hilbertUnionGraphMap ℂ 0 0).imageι)
      (emptyBothOrderedInputSignSheaf ℂ)
    (∑ d ∈ Finset.range (r + 1), (-1 : ℂ) ^ d *
      LinearMap.trace ℂ (schemeModulePointTor p A d) LinearMap.id) =
        monomialPolynomialTorEulerTraceAllLengths (n := 0) (m := 0) ℂ ⊥ ⊥ ⊥
          (by simp) (by simp) (by simp) q t⁻¹ :=
  emptyBothGraphSignPointTorEuler_eq_polynomialTorEulerTrace ℂ p r q t⁻¹

/-- The native derived sign character on the left-empty union graph. -/
theorem leftEmptyGraphDerivedCharacter (D : YoungDiagram) (hn : 0 < D.card) (ev : QTField →+* ℂ) :
    let q := Units.map (RingHom.toMonoidHom ev) (Units.mk0 qParameter qParameter_ne_zero)
    let t := Units.map (RingHom.toMonoidHom ev) (Units.mk0 tParameter tParameter_ne_zero)
    let j := emptyLeftNativeGraphAmbientIso ℂ hn
    let p := emptyLeftOrderedNativeMatchingToHilbertAmbient ℂ hn
    let m := emptyLeftOrderedNativeMatchingIso ℂ hn
    let hp := emptyLeftOrderedNativeMatching_normalizedGraphAmbient ℂ hn
    let F := schemeModuleTensor (schemeClosedStructureModule (hilbertUnionGraphMap ℂ 0 D.card).imageι)
      ((emptyInputOrderedInputSignSheaf ℂ hn).restrict j.hom)
    ∃ (eF : F ≅ emptyInputMatchingOriginalSignSheaf ℂ hn m j p hp) (r : ℕ),
      (schemeModuleClosedTensorQuotient (hilbertUnionGraphMap ℂ 0 D.card).imageι
        ((emptyInputOrderedInputSignSheaf ℂ hn).restrict j.hom)) ≫ eF.hom =
        (Scheme.Modules.restrictFunctor j.hom).map (emptyInputMatchingSignRestrictionViaIso ℂ hn m) ≫
          (emptyInputMatchingOriginalSignRestrictIso ℂ hn m j p hp).hom ∧
      ∀ N, r ≤ N →
      emptyInputOriginalGraphPointSignEuler ℂ D hn m j p hp ev F eF N =
      monomialPolynomialTorEulerTraceAllLengths (n := 0) (m := D.card) ℂ ⊥ D D
        rfl rfl (Nat.zero_add D.card).symm q t⁻¹ := by
  intro q t j p m hp F
  let : Flat (isospectralToHilbert ℂ hn) := isospectralFlatComplex D.card hn
  obtain ⟨eF, hF⟩ := exists_emptyLeftOriginalAmbientLiteralGraphSignIso_of_flat_of_socle ℂ hn punctualSocleComplex
  obtain ⟨r, hr⟩ := exists_emptyInputOriginalPointSignEuler_eq_monomialPolynomialTor ℂ D hn m j p hp ev
    isospectralFlatComplex punctualSocleComplex
  refine ⟨eF, r, ?_, ?_⟩
  · apply hF
  · intro N hN
    have hMatching := emptyInputOriginalGraphPointSignEuler_eq_matching ℂ D hn m j p hp ev F eF N
    exact hMatching.trans (hr N hN).1

/-- The native derived sign character on the right-empty union graph. -/
theorem rightEmptyGraphDerivedCharacter (D : YoungDiagram) (hn : 0 < D.card) (ev : QTField →+* ℂ) :
    let q := Units.map (RingHom.toMonoidHom ev) (Units.mk0 qParameter qParameter_ne_zero)
    let t := Units.map (RingHom.toMonoidHom ev) (Units.mk0 tParameter tParameter_ne_zero)
    let j := emptyRightNativeGraphAmbientIso ℂ hn
    let p := emptyRightOrderedNativeMatchingToHilbertAmbient ℂ hn
    let m := emptyRightOrderedNativeMatchingIso ℂ hn
    let hp := emptyRightOrderedNativeMatching_normalizedGraphAmbient ℂ hn
    let F := schemeModuleTensor (schemeClosedStructureModule (hilbertUnionGraphMap ℂ D.card 0).imageι)
      ((emptyInputOrderedInputSignSheaf ℂ hn).restrict j.hom)
    ∃ (eF : F ≅ emptyInputMatchingOriginalSignSheaf ℂ hn m j p hp) (r : ℕ),
      (schemeModuleClosedTensorQuotient (hilbertUnionGraphMap ℂ D.card 0).imageι
        ((emptyInputOrderedInputSignSheaf ℂ hn).restrict j.hom)) ≫ eF.hom =
        (Scheme.Modules.restrictFunctor j.hom).map (emptyInputMatchingSignRestrictionViaIso ℂ hn m) ≫
          (emptyInputMatchingOriginalSignRestrictIso ℂ hn m j p hp).hom ∧
      ∀ N, r ≤ N →
      emptyInputOriginalGraphPointSignEuler ℂ D hn m j p hp ev F eF N =
      monomialPolynomialTorEulerTraceAllLengths (n := D.card) (m := 0) ℂ D ⊥ D rfl rfl rfl q t⁻¹ := by
  intro q t j p m hp F
  let : Flat (isospectralToHilbert ℂ hn) := isospectralFlatComplex D.card hn
  obtain ⟨eF, hF⟩ := exists_emptyRightOriginalAmbientLiteralGraphSignIso_of_flat_of_socle ℂ hn punctualSocleComplex
  obtain ⟨r, hr⟩ := exists_emptyInputOriginalPointSignEuler_eq_monomialPolynomialTor ℂ D hn m j p hp ev
    isospectralFlatComplex punctualSocleComplex
  refine ⟨eF, r, ?_, ?_⟩
  · apply hF
  · intro N hN
    have hMatching := emptyInputOriginalGraphPointSignEuler_eq_matching ℂ D hn m j p hp ev F eF N
    exact hMatching.trans (hr N hN).2

/-- The all-length character vanishes at points outside the actual union graph. -/
theorem orderedPolynomialTorCharacterVanishingOutsideGraph (T : DiagramTriple)
    (h : T.output.card = T.left.card + T.right.card) (ev : QTField →+* ℂ)
    (hp : (hilbertDiagramTriplePoint T h) (IsLocalRing.closedPoint ℂ) ∉
      Set.range (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι) :
    let q := Units.map ev.toMonoidHom (Units.mk0 qParameter qParameter_ne_zero)
    let t := Units.map ev.toMonoidHom (Units.mk0 tParameter tParameter_ne_zero)
    monomialPolynomialTorEulerTraceAllLengths ℂ T.left T.right T.output rfl rfl h q t⁻¹ = 0 :=
  monomialPolynomialTorEulerTraceAllLengths_eq_zero_of_not_mem_graph
    isospectralFlatComplex punctualSocleComplex T h ev hp

set_option maxHeartbeats 1500000 in
/-- The derived character on the original graph stalk is the alternating
block-sign character on the polynomial Tor of the ordered fibres. -/
theorem orderedPolynomialTorCharacterAtGraphPoint {n m r : ℕ} (D E L : YoungDiagram)
    (hD : D.card = n) (hE : E.card = m) (hL : L.card = n + m) (hn : 0 < n) (hm : 0 < m)
    (ev : QTField →+* ℂ) (hr : 2 * (n + m) ≤ r)
    (z : Spec (CommRingCat.of ℂ) ⟶ globalUnionGraphClosure ℂ hn hm (Nat.add_pos_left hn m))
    (hz : z ≫ (globalUnionGraphMap ℂ hn hm (Nat.add_pos_left hn m)).imageι =
      globalGraphMonomialPoint ℂ (fun s ↦ match s with
        | .left => D
        | .right => E
        | .output => L) hn hm ⟨hD, hE, hL⟩) :
    let ds : Role → YoungDiagram := fun s ↦ match s with
      | .left => D
      | .right => E
      | .output => L
    let q := Units.map (RingHom.toMonoidHom ev) (Units.mk0 qParameter qParameter_ne_zero)
    let t := Units.map (RingHom.toMonoidHom ev) (Units.mk0 tParameter tParameter_ne_zero)
    ∃ germ : ActualGraphChartGerm ℂ (monomialFerrersIndexOfCard D hD)
        (monomialFerrersIndexOfCard E hE) (monomialFerrersIndexOfCard L hL) hn hm z,
      let g := monomialGraphMatchingSignAction ℂ _ _ _ hn hm z germ ds ⟨hD, hE, hL⟩ q⁻¹ t hz
      actualGraphWeightedPointEulerTrace ℂ ds hn hm ⟨hD, hE, hL⟩ z ev hz g r =
        monomialPolynomialTorEulerTrace ℂ D E L hD hE hL hn hm q t⁻¹ := by
  let h := Nat.add_pos_left hn m
  let : Flat (isospectralToHilbert ℂ hn) := isospectralFlatComplex n hn
  let : Flat (isospectralToHilbert ℂ hm) := isospectralFlatComplex m hm
  let : Flat (isospectralToHilbert ℂ h) := isospectralFlatComplex (n + m) h
  intro ds q t
  obtain ⟨germ, _⟩ := exists_monomialGraphChartGerm ℂ hn hm z ds ⟨hD, hE, hL⟩ hz
  refine ⟨germ, ?_⟩
  have hGraph := monomialMatchingSignEulerTrace_eq_actualGraphStalk ℂ D E L hD hE hL hn hm z germ ev
    punctualSocleComplex hz r
  simp only [inv_inv] at hGraph
  dsimp only [ds, q, t]
  refine hGraph.symm.trans ?_
  rw [monomialMatchingSignEulerTrace_stable ℂ D E L hD hE hL hn hm q t⁻¹ r hr,
    ← monomialPolynomialTorEulerTrace_eq_matchingSignEulerTrace ℂ D E L hD hE hL hn hm q t⁻¹]

/-- An LR-one coefficient is a hook product with bounded exponents. The sets of
cells that give the coefficient are those whose signed hook counts are these
exponents, and there is such a set. -/
theorem macdonaldHookFactorization (T : DiagramTriple)
    (hOne : LR.coefficient T.left T.right T.output = 1) :
    ∃ β : Hook →₀ ℤ,
      (∀ a l, -(hookMultiplicity T.left a l : ℤ) - hookMultiplicity T.right a l ≤ β (a, l) ∧
        β (a, l) ≤ hookMultiplicity T.output a l) ∧
      stableStructureCoeff T.left T.right T.output = hookProduct β ∧
      (∀ S : Finset (Role × (ℕ × ℕ)),
        T.selectedCellProduct S = stableStructureCoeff T.left T.right T.output ↔
          ∀ a l, (T.selectedHookCount S .output a l : ℤ) -
            T.selectedHookCount S .left a l - T.selectedHookCount S .right a l = β (a, l)) ∧
      ∃ S ⊆ T.taggedCells,
        stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S :=
  T.exists_bounded_hook_exponents_of_LROne isospectralFlatComplex punctualSocleComplex ressayreSufficiency hOne

/-- Every selection that gives the coefficient has as many cells of the output
as cells of the two inputs together. This holds for every triple. -/
theorem selectionBalance (T : DiagramTriple) (S : Finset (Role × (ℕ × ℕ)))
    (hProduct : stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S) :
    (S.filter fun p ↦ p.1 = .output).card =
      (S.filter fun p ↦ p.1 = .left).card + (S.filter fun p ↦ p.1 = .right).card :=
  T.card_balance_of_selectedCellProduct S hProduct

/-- Recover each signed hook exponent from the computed stretched
first-order differences. -/
theorem macdonaldHookExponents (T : DiagramTriple)
    (hOne : LR.coefficient T.left T.right T.output = 1)
    (β : Hook →₀ ℤ) (hβ : stableStructureCoeff T.left T.right T.output = hookProduct β) :
    (∀ a l, T.output.colLen 0 ≤ l → β (a, l) = 0) ∧
    ∀ (a : ℕ) (l : Fin (T.output.colLen 0)),
      β (a, l) = ∑ u ∈ Finset.range (a + 1),
        (T.computeStretchedFirstOrder (T.output.colLen 0 * u + l + 1) -
         T.computeStretchedFirstOrder (T.output.colLen 0 * u + l)) :=
  T.hook_exponents_eq_stretched_firstOrder_of_LROne isospectralFlatComplex punctualSocleComplex ressayreSufficiency hOne β hβ

/-- Every selection that gives the Macdonald coefficient gives the monic Jack
coefficient. -/
theorem jackCellSelection (T : DiagramTriple) (S : Finset (Role × (ℕ × ℕ)))
    (hProduct : stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S) :
    Jack.stableJackStructureCoeff T.left T.right T.output = Jack.selectedJackCellProduct T S :=
  Jack.stableJackStructureCoeff_eq_selectedJackCellProduct T S hProduct

/-- The horizontal Pieri formula. The coefficient is the product over the cells
of the output in the columns that meet the strip, divided by the product over
the cells of the left input in these columns and over all cells of the row. -/
theorem horizontalPieriCells {lam nu : YoungDiagram} {r : ℕ}
    (hStrip : LR.HorizontalStrip lam nu) (hSize : nu.card = lam.card + r) :
    let T : DiagramTriple := ⟨lam, LR.rowShape r, nu⟩
    stableStructureCoeff T.left T.right T.output = T.selectedCellProduct T.pieriCells :=
  stableStructureCoeff_horizontalStrip_eq_pieriProduct hStrip hSize

/-- Every selection that gives the coefficient writes the integral Jack pairing
as a product of one upper or lower hook per cell, with equal counts. -/
theorem integralJackPairing {N d e : ℕ} (h : d + e ≤ N)
    (p : d.Partition) (q : e.Partition) (r : (d + e).Partition) :
    let T : DiagramTriple := ⟨YoungDiagram.ofPartition p, YoungDiagram.ofPartition q, YoungDiagram.ofPartition r⟩
    ∀ S ⊆ T.taggedCells, stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S →
      Jack.jackHomPairing h (multiplyHomogeneous N d e (Jack.integralJackP (by omega) p)
        (Jack.integralJackP (by omega) q)) (Jack.integralJackP h r) =
        (∏ c ∈ T.taggedCells, Jack.assignedJackHook T S c) ∧
      (T.taggedCells.filter (Jack.usesUpperJackHook S)).card = T.output.card ∧
      (T.taggedCells.filter (fun c ↦ ¬ Jack.usesUpperJackHook S c)).card = T.output.card :=
  fun _ hS hProduct ↦ Jack.jackHomPairing_multiply_integralJackP_eq_assigned h p q r hS hProduct

/-- Every selection that gives the coefficient writes the integral Macdonald
pairing as a product of one upper or lower hook per cell, with equal counts. -/
theorem integralMacdonaldPairing {N d e : ℕ} (h : d + e ≤ N)
    (p : d.Partition) (q : e.Partition) (r : (d + e).Partition) :
    let T : DiagramTriple := ⟨YoungDiagram.ofPartition p, YoungDiagram.ofPartition q, YoungDiagram.ofPartition r⟩
    ∀ S ⊆ T.taggedCells, stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S →
      KernelJet.genericPairing N (d + e)
        (multiplyHomogeneous N d e (integralMacdonaldP (by omega) p) (integralMacdonaldP (by omega) q))
        (integralMacdonaldP h r) =
          algebraMap QTPolynomial QTField (∏ c ∈ T.taggedCells, assignedMacdonaldHook T S c) ∧
      (T.taggedCells.filter (usesUpperMacdonaldHook S)).card = T.output.card ∧
      (T.taggedCells.filter (fun c ↦ ¬ usesUpperMacdonaldHook S c)).card = T.output.card :=
  fun _ hS hProduct ↦ genericPairing_multiply_integralMacdonaldP_eq_assigned h p q r hS hProduct

/-- Stretching by a positive factor replicates every arm block of the
signed hook exponent table. -/
theorem macdonaldHookReplication (T : DiagramTriple) {N : ℕ} (hN : 0 < N)
    (hOne : LR.coefficient T.left T.right T.output = 1)
    (β : Hook →₀ ℤ) (hβ : stableStructureCoeff T.left T.right T.output = hookProduct β) :
    stableStructureCoeff (QtSelection.stretch N T.left) (QtSelection.stretch N T.right)
      (QtSelection.stretch N T.output) = hookProduct (replicateHookTable N β) :=
  T.stableStructureCoeff_stretch_eq_replicateHookProduct_of_LROne isospectralFlatComplex punctualSocleComplex ressayreSufficiency hN hOne β hβ

/-- Stable Macdonald support is Littlewood–Richardson positivity. -/
theorem macdonaldSupport (D E L : YoungDiagram) :
    stableStructureCoeff D E L ≠ 0 ↔ 0 < LR.coefficient D E L :=
  stableStructureCoeff_ne_zero_iff_lrCoefficient_pos isospectralFlatComplex punctualSocleComplex ressayreSufficiency D E L

set_option maxHeartbeats 1200000 in
/-- A nonzero stable coefficient gives a surjection from the actual ordered
output fibre to the tensor product of the two actual ordered input fibres. -/
theorem monomialOrderedFiberSurjection (T : DiagramTriple) (h : T.output.card = T.left.card + T.right.card)
    (hn : 0 < T.left.card) (hm : 0 < T.right.card)
    (hCoeff : stableStructureCoeff T.left T.right T.output ≠ 0) :
    ∃ g : monomialIsospectralFiberRing ℂ T.output →ₐ[ℂ]
        monomialIsospectralFiberRing ℂ T.left ⊗[ℂ] monomialIsospectralFiberRing ℂ T.right,
      Function.Surjective g ∧
      ∀ (i : OrderedLabel (T.left.card + T.right.card)) (b : Bool),
        g (monomialIsospectralFiberCoordinate ℂ T.output (Equiv.ulift.symm (Fin.cast h.symm i.down), b)) =
          orderedAppend
            (fun v ↦ monomialIsospectralFiberCoordinate ℂ T.left (v, b) ⊗ₜ[ℂ]
              (1 : monomialIsospectralFiberRing ℂ T.right))
            (fun v ↦ (1 : monomialIsospectralFiberRing ℂ T.left) ⊗ₜ[ℂ]
              monomialIsospectralFiberCoordinate ℂ T.right (v, b)) i := by
  let hPos := Nat.add_pos_left hn T.right.card
  let : Flat (isospectralToHilbert ℂ hn) := isospectralFlatComplex T.left.card hn
  let : Flat (isospectralToHilbert ℂ hm) := isospectralFlatComplex T.right.card hm
  let : Flat (isospectralToHilbert ℂ hPos) := isospectralFlatComplex (T.left.card + T.right.card) hPos
  obtain ⟨z, hz⟩ := exists_graphMonomialPointLift_of_stableStructureCoeff_ne_zero ℂ T.left T.right T.output
    rfl rfl h hn hm qtComplexEmbedding punctualSocleComplex hCoeff
  exact exists_monomialOrderedFiberSurjection_of_graphPoint ℂ T h hn hm punctualSocleComplex z hz

/-- The ordered-fibre surjection for a nonzero coefficient, including
the tensor unit cases when an input is empty. -/
theorem monomialOrderedFiberSurjection_allLengths (T : DiagramTriple)
    (h : T.output.card = T.left.card + T.right.card)
    (hCoeff : stableStructureCoeff T.left T.right T.output ≠ 0) :
    ∃ g : monomialIsospectralFiberRing ℂ T.output →ₐ[ℂ]
        monomialIsospectralFiberRing ℂ T.left ⊗[ℂ] monomialIsospectralFiberRing ℂ T.right,
      Function.Surjective g := by
  rcases T with ⟨D, E, L⟩
  change stableStructureCoeff D E L ≠ 0 at hCoeff
  by_cases hn : 0 < D.card
  · by_cases hm : 0 < E.card
    · obtain ⟨g, hg, _⟩ := monomialOrderedFiberSurjection ⟨D, E, L⟩ h hn hm hCoeff
      exact ⟨g, hg⟩
    · have hE := eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hm)
      subst E
      rw [stableStructureCoeff_comm] at hCoeff
      have hL := eq_of_stableStructureCoeff_bot_left_ne_zero hCoeff
      subst L
      let e := monomialEmptyRightOrderedFiberEquiv ℂ D
      exact ⟨e.toAlgHom, e.surjective⟩
  · have hD := eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hn)
    subst D
    have hL := eq_of_stableStructureCoeff_bot_left_ne_zero hCoeff
    subst L
    let e := monomialEmptyLeftOrderedFiberEquiv ℂ E
    exact ⟨e.toAlgHom, e.surjective⟩

/-- Stable Jack support is Littlewood–Richardson positivity. -/
theorem jackSupport (D E L : YoungDiagram) :
    Jack.stableJackStructureCoeff D E L ≠ 0 ↔ 0 < LR.coefficient D E L :=
  stableJackStructureCoeff_ne_zero_iff_lrCoefficient_pos isospectralFlatComplex punctualSocleComplex ressayreSufficiency D E L

/-- An LR-one coefficient has a polynomial quotient presentation positive
on the entire real open unit square. -/
theorem macdonaldPositiveOpenUnitSquare (T : DiagramTriple)
    (hOne : LR.coefficient T.left T.right T.output = 1) :
    ∃ P Q : QTPolynomial,
      stableStructureCoeff T.left T.right T.output =
        algebraMap QTPolynomial QTField P / algebraMap QTPolynomial QTField Q ∧
      ∀ {q t : ℝ}, 0 < q → q < 1 → 0 < t → t < 1 →
        0 < evalQTPolynomialReal q t P ∧ 0 < evalQTPolynomialReal q t Q := by
  obtain ⟨β, _, hβ, _⟩ := macdonaldHookFactorization T hOne
  rw [hβ]
  exact hookProduct_exists_positive_quotient_open_unit_square β

/-- Membership and smoothness on the full Hilbert union graph are detected by
Littlewood–Richardson coefficients. The tangent ranks at a smooth point
recover the signed hook exponents. -/
theorem monomialUnionGraphGeometry (T : DiagramTriple) (h : T.output.card = T.left.card + T.right.card) :
    let f := hilbertUnionGraphMap ℂ T.left.card T.right.card
    let p := hilbertDiagramTriplePoint T h
    let q := p (IsLocalRing.closedPoint ℂ)
    let smooth := ∃ z : Spec (CommRingCat.of ℂ) ⟶ f.image,
      z ≫ f.imageι = p ∧
        z (IsLocalRing.closedPoint ℂ) ∈ (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card).smoothLocus
    (q ∈ closure (Set.range f) ↔ 0 < LR.coefficient T.left T.right T.output) ∧
    (q ∈ closure (Set.range f) ↔ stableStructureCoeff T.left T.right T.output ≠ 0) ∧
    (smooth ↔ LR.coefficient T.left T.right T.output = 1) ∧
    (smooth → HilbertMonomialTangentRanks T h) := by
  intro f p q smooth
  obtain ⟨hGraph, hCoeff, hSmooth⟩ :=
    monomialUnionGraph_geometry_of_isospectralFlat_and_punctualSocle isospectralFlatComplex punctualSocleComplex T h
  refine ⟨hGraph, hCoeff, hSmooth, ?_⟩
  rintro ⟨z, hz, hs⟩
  exact hilbertMonomialTangentRanks_of_smooth isospectralFlatComplex punctualSocleComplex T h z hz hs

/-- At a smooth point of the full union graph, the lower tangent sector
dimensions give the signed hook exponents in the Euler product. -/
theorem monomialUnionGraphEulerProduct (T : DiagramTriple) (h : T.output.card = T.left.card + T.right.card)
    (z : Spec (CommRingCat.of ℂ) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image)
    (hz : z ≫ (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι = hilbertDiagramTriplePoint T h)
    (hs : z (IsLocalRing.closedPoint ℂ) ∈ (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card).smoothLocus) :
    LR.coefficient T.left T.right T.output = 1 ∧
      ∃ (V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram)) (β : Hook →₀ ℤ),
        (∀ φ, φ ∈ V ↔ HilbertGraphTangentLifts T h φ) ∧
        stableStructureCoeff T.left T.right T.output = hookProduct β ∧
        ∀ a l, β (a, l) = (lowerHookSectorRank ℂ T.diagram V a l : ℤ) -
          hookMultiplicity T.left a l - hookMultiplicity T.right a l := by
  have hGeometry := monomialUnionGraphGeometry T h
  have hOne := hGeometry.2.2.1.mp ⟨z, hz, hs⟩
  obtain ⟨β, _, hProduct, _, _⟩ := macdonaldHookFactorization T hOne
  obtain ⟨V, hV, hRank⟩ := hGeometry.2.2.2 ⟨z, hz, hs⟩
  refine ⟨hOne, V, β, hV, hProduct, fun a l ↦ ?_⟩
  rw [hRank β hProduct a l]
  omega

end QtSelection.MainResults
