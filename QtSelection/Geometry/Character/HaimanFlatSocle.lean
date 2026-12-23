import Mathlib.Algebra.CharZero.Infinite
import QtSelection.Geometry.Character.HaimanCoefficientExtension
import QtSelection.Geometry.Character.HaimanFlatSocleConsequences
import QtSelection.Geometry.Character.HaimanGlobalDeterminantPairing
import QtSelection.Geometry.Character.HaimanNestedDeterminantInduction
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualNormalizedScalar
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapAgreement

/-!
# Flatness and the punctual socle theorem for the plane isospectral Hilbert scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

namespace QtSelection.Geometry.Character

open Canonical Cohomology Column MonomialChart.Atlas MonomialChart.Representable

universe u

section

set_option maxHeartbeats 1500000

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]

/-- The canonical determinant comparison supplies the local inductive
criterion on every Ferrers chart. -/
theorem orderedNestedLocalDualComparison : OrderedNestedLocalDualComparison K := by
  apply orderedNestedLocalDualComparison_of_determinant K
  intro k _ _ hSocle
  exact exists_orderedCanonicalDualNormalizedDeterminantIso_scalar K k hSocle
    (orderedCanonicalDualNormalizedInverseIntersectionAgreement_unconditional K k hSocle)

/-- In characteristic zero over an algebraically closed field, the
isospectral projection is flat in every positive length and its punctual
ordered fibres have one-dimensional socle. -/
theorem isospectralFlat_and_punctualSocle :
    (∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert K hn)) ∧ punctualOrderedFiberSocleOne K :=
  isospectralFlat_and_punctualSocle_of_orderedNestedLocalDualComparison K (orderedNestedLocalDualComparison K)

/-- The finite isospectral projection has rank `n!` everywhere. -/
theorem isospectralProjection_rank {n : ℕ} (hn : 0 < n) (x : ferrersScheme K hn) :
    (isospectralToHilbert K hn).finrank x = n.factorial := by
  let : Flat (isospectralToHilbert K hn) := (isospectralFlat_and_punctualSocle K).1 n hn
  exact isospectralToHilbert_finrank_of_flat K hn x

/-- Every actual isospectral stalk has depth equal to its Krull dimension. -/
theorem isospectralStalk_depth_eq_dimension {n : ℕ} (hn : 0 < n) (x : isospectralHilbertScheme K hn) :
    let R := (isospectralHilbertScheme K hn).presheaf.stalk x
    (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R := by
  let : Flat (isospectralToHilbert K hn) := (isospectralFlat_and_punctualSocle K).1 n hn
  exact isospectralScheme_depth_eq_ringKrullDim_of_flat K hn x

/-- Every actual isospectral stalk is Gorenstein, with its self-module
having injective dimension at most `2*n`. -/
theorem isospectralStalk_gorenstein {n : ℕ} (hn : 0 < n) (x : isospectralHilbertScheme K hn) :
    let R := (isospectralHilbertScheme K hn).presheaf.stalk x
    IsNoetherianRing R ∧ HasInjectiveDimensionLE (ModuleCat.of R R) (2 * n) := by
  let : Flat (isospectralToHilbert K hn) := (isospectralFlat_and_punctualSocle K).1 n hn
  exact isospectralScheme_stalk_noetherian_and_selfModule_hasInjectiveDimensionLE K hn
    (isospectralFlat_and_punctualSocle K).2 x

/-- The determinant alternation descends uniquely from the tautological
tensor power and defines a perfect product pairing on a Ferrers chart. -/
theorem isospectralChart_perfectDeterminantPairing {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n) :
    let A := CoordinateRing K (ferrersWords D)
    ∃! a : reducedOrderedChartRing K D →ₗ[A] A,
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D ∧
        Function.Bijective (splittingProductPairing a) := by
  let : Flat (isospectralToHilbert K hn) := (isospectralFlat_and_punctualSocle K).1 n hn
  exact reducedOrderedChart_existsUnique_perfect_alternate_of_flat_of_socle K D hn
    (isospectralFlat_and_punctualSocle K).2

/-- The global determinant-valued product pairing is perfect. -/
theorem isospectralDeterminantPairing_isPerfect (k : ℕ) :
    IsIso (schemeModuleTensorCurry (ferrersTautologicalDeterminantPairing K k)) := by
  let : Flat (isospectralToHilbert K (Nat.succ_pos k)) :=
    (isospectralFlat_and_punctualSocle K).1 _ (Nat.succ_pos k)
  exact ferrersTautologicalDeterminantPairingAdjoint_isIso K k (isospectralFlat_and_punctualSocle K).2

end

/-- The length-zero isospectral projection is flat of rank `0! = 1`. -/
theorem isospectralProjection_zero_flat_and_rank (K : Type u) [Field K] :
    Flat (isospectralToHilbertZero K) ∧ (isospectralToHilbertZero K).finrank = 1 :=
  ⟨inferInstance, Scheme.Hom.finrank_eq_one_of_isIso (isospectralToHilbertZero K)⟩

/-- The isospectral projection is flat over any characteristic-zero field. -/
theorem isospectralFlat_characteristicZero (k : Type u) [Field k] [CharZero k] {n : ℕ} (hn : 0 < n) :
    Flat (isospectralToHilbert k hn) := by
  let : Flat (isospectralToHilbert (AlgebraicClosure k) hn) :=
    (isospectralFlat_and_punctualSocle (AlgebraicClosure k)).1 n hn
  exact isospectralToHilbert_flat_of_coefficientExtension k (AlgebraicClosure k) hn

set_option maxHeartbeats 750000 in
/-- The graded Frobenius characteristic of the actual monomial fibre is
the modified Macdonald polynomial at the parameters `(q,t⁻¹)`. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords
    (D : YoungDiagram) (hD : 0 < D.card) {N : ℕ} (hN : D.card ≤ N) :
    monomialIsospectralFiberFrobeniusCoordinates QTField D hD qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords hN (D.toPartition rfl) := by
  let : Flat (isospectralToHilbert QTField hD) := isospectralFlat_characteristicZero QTField hD
  exact monomialIsospectralFiberFrobeniusCoordinates_eq_modifiedMacdonaldCoords_of_flat D hD hN

/-- The same actual fibre character after evaluation of the two torus
parameters, in particular over `ℂ`. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_mapped_modifiedMacdonaldCoords
    (K : Type) [Field K] [CharZero K] (D : YoungDiagram) (hD : 0 < D.card)
    (ev : QTField →+* K) {N : ℕ} (hN : D.card ≤ N)
    (a b : Kˣ) (ha : (a : K) = ev qParameter) (hb : (b : K) = ev tParameter⁻¹) :
    monomialIsospectralFiberFrobeniusCoordinates K D hD (a : K) (b : K) =
      fun r ↦ ev (modifiedMacdonaldCoords hN (D.toPartition rfl) r) := by
  let : Flat (isospectralToHilbert K hD) := isospectralFlat_characteristicZero K hD
  exact monomialIsospectralFiberFrobeniusCoordinates_eq_mapped_modifiedMacdonaldCoords_of_flat
    K D hD ev hN a b ha hb

end QtSelection.Geometry.Character
