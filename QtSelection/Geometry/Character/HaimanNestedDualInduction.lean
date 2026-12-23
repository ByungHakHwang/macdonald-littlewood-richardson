import QtSelection.Geometry.Character.IsospectralFlatOfDualAcyclic
import QtSelection.Geometry.Character.PunctualSocleSmallLengths
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualDerivedAllLengths
import QtSelection.Geometry.Canonical.PerfectPairingThroughLocalization

/-!
# The Haiman induction from the ordered nested dual comparison
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

private theorem isospectralToHilbert_flat_of_le_three {n : ℕ} (hn : 0 < n) (h : n ≤ 3) :
    Flat (isospectralToHilbert K hn) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  interval_cases n
  · infer_instance
  · exact lengthTwoIsospectralToHilbert_flat K
  · exact lengthThreeIsospectralToHilbert_flat K

/-- The affine conclusions of the ordered nested dual comparison at the
next length: the positive dual vanishes at maximal stalks, and the ordinary
relative dual is trivial over each ordered Ferrers chart. -/
structure IsospectralDualLineAtLength (n : ℕ) : Prop where
  positive_zero : ∀ (D : FerrersIndex.{u} n)
    (p : Ideal (CoordinateRing K (ferrersWords D))) [p.IsMaximal] (i : ℕ),
      Subsingleton (Ext (localizedOrderedChartModule K D p)
        (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) (i + 1))
  chart_line : ∀ D : FerrersIndex.{u} n,
    Nonempty (reducedOrderedChartRing K D ≃ₗ[reducedOrderedChartRing K D]
      affineAlgebraDual (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D))

/-- The positive dual vanishes at maximal localizations, and their
degree-zero relative dual is free of rank one over the localized algebra. -/
structure IsospectralLocalDualLineAtLength (n : ℕ) : Prop where
  positive_zero : ∀ (D : FerrersIndex.{u} n)
    (p : Ideal (CoordinateRing K (ferrersWords D))) [p.IsMaximal] (i : ℕ),
      Subsingleton (Ext (localizedOrderedChartModule K D p)
        (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) (i + 1))
  local_line : ∀ (D : FerrersIndex.{u} n) (p : Ideal (CoordinateRing K (ferrersWords D))) [p.IsMaximal],
    HasLocalizedAffineDualLine (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D) p

variable [IsAlgClosed K]

/-- The comparison used in the length induction. The next affine derived dual
line is deduced from predecessor flatness and punctual socles, and from the
canonical ordered nested structure comparison. -/
def OrderedNestedDualComparison : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∀ j ≤ k, Flat (isospectralToHilbert K (Nat.succ_pos j))) →
    (∀ j ≤ k + 1, punctualOrderedFiberSocleOneAt K j) →
    StructureComparisonIsIso (orderedNestedFirstToLarge K k) →
    IsospectralDualLineAtLength K (k + 2)

/-- The local comparison may supply the degree-zero dual line after
localization while retaining the same Ext vanishing. -/
def OrderedNestedLocalDualComparison : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∀ j ≤ k, Flat (isospectralToHilbert K (Nat.succ_pos j))) →
    (∀ j ≤ k + 1, punctualOrderedFiberSocleOneAt K j) →
    StructureComparisonIsIso (orderedNestedFirstToLarge K k) →
    IsospectralLocalDualLineAtLength K (k + 2)

omit [IsAlgClosed K] in
private theorem punctualSocleAtLength_of_dualLine {n : ℕ} (hn : 0 < n)
    [Flat (isospectralToHilbert K hn)] (h : IsospectralDualLineAtLength K n) :
    punctualOrderedFiberSocleOneAt K n := by
  apply punctualOrderedFiberSocleOneAt_of_dualLines K hn
  intro D
  obtain ⟨e⟩ := h.chart_line D
  refine ⟨Module.Flat.of_linearEquiv e.symm, fun p ↦ ?_⟩
  let : Nontrivial (reducedOrderedChartRing K D) := p.nontrivial
  rw [← Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_self]
  rfl

omit [IsAlgClosed K] in
private theorem punctualSocleAtLength_of_localDualLine {n : ℕ} (hn : 0 < n)
    [Flat (isospectralToHilbert K hn)] (h : IsospectralLocalDualLineAtLength K n) :
    punctualOrderedFiberSocleOneAt K n := by
  intro D _ _ hn' c hCycle
  let R := CoordinateRing K (ferrersWords D)
  let B := reducedOrderedChartRing K D
  let p := RingHom.ker (algebraMap R K)
  have hSurj : Function.Surjective (algebraMap R K) :=
    fun a ↦ ⟨algebraMap K R a, by simp [← IsScalarTower.algebraMap_apply K R K]⟩
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hSurj
  let : Module.Finite R B := reducedOrderedChartRing_finite K D hn
  let : Module.Flat R B := reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K D hn
  let : Algebra.FiniteType K R := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  let : Module.FinitePresentation R B := Module.finitePresentation_of_finite R B
  let : Module.Projective R B := Module.Flat.projective_of_finitePresentation
  let : IsLocalRing (orderedChartFiberRing K D K) :=
    orderedChartPunctualFiberRing_isLocalRing K K D hn' c hCycle
  let : Module.Finite K (orderedChartFiberRing K D K) := orderedChartFiberRing_finite K D K hn'
  have hUnits (y : p.primeCompl) : IsUnit (algebraMap R K y) :=
    isUnit_iff_ne_zero.mpr y.property
  obtain ⟨τ, hτ⟩ := exists_perfectPairing_of_localizedDual R B K p hUnits (h.local_line D p)
  have hResidue := orderedChartPunctualFiberRing_exists_scalar_sub_mem_maximalIdeal K K D hn' c hCycle
  exact ((splittingProductPairing_bijective_iff_socle τ hResidue).mp hτ).1

private theorem isospectralFlat_and_punctualSocle_induction
    (h : ∀ k : ℕ, 2 ≤ k →
      (∀ j ≤ k, Flat (isospectralToHilbert K (Nat.succ_pos j))) →
      (∀ j ≤ k + 1, punctualOrderedFiberSocleOneAt K j) →
      StructureComparisonIsIso (orderedNestedFirstToLarge K k) →
      (∀ hn : 0 < k + 2, Flat (isospectralToHilbert K hn)) ∧ punctualOrderedFiberSocleOneAt K (k + 2)) :
    (∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert K hn)) ∧
      punctualOrderedFiberSocleOne K := by
  have hLengths (n : ℕ) :
      (∀ hn : 0 < n, Flat (isospectralToHilbert K hn)) ∧ punctualOrderedFiberSocleOneAt K n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hSmall : n ≤ 3
      · exact ⟨fun hn ↦ isospectralToHilbert_flat_of_le_three K hn hSmall,
          punctualOrderedFiberSocleOneAt_of_le_three K hSmall⟩
      let k := n - 2
      have hn : n = k + 2 := by omega
      have hk : 2 ≤ k := by omega
      have hFlat (j : ℕ) (hj : j ≤ k) : Flat (isospectralToHilbert K (Nat.succ_pos j)) :=
        (ih (j + 1) (by omega)).1 (Nat.succ_pos j)
      have hSocle (j : ℕ) (hj : j ≤ k + 1) : punctualOrderedFiberSocleOneAt K j :=
        (ih j (by omega)).2
      have hRg := structureComparisonIsIso_orderedNestedFirstToLarge_of_smaller_flat_range K k hFlat
      exact hn ▸ h k hk hFlat hSocle hRg
  refine ⟨fun n ↦ (hLengths n).1, ?_⟩
  intro n D _ _ hn c hCycle
  exact (hLengths n).2 D hn c hCycle

/-- The relative dual comparison gives simultaneous flatness and
punctual socle dimension one in all lengths. -/
theorem isospectralFlat_and_punctualSocle_of_orderedNestedDualComparison
    (h : OrderedNestedDualComparison K) :
    (∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert K hn)) ∧
      punctualOrderedFiberSocleOne K := by
  apply isospectralFlat_and_punctualSocle_induction K
  intro k hk hFlat hSocle hRg
  have hDual := h k hk hFlat hSocle hRg
  have hF (hn : 0 < k + 2) : Flat (isospectralToHilbert K hn) :=
    isospectralToHilbert_flat_of_localizedDualExt_vanishing K hn hDual.positive_zero
  let hp : 0 < k + 2 := by omega
  let : Flat (isospectralToHilbert K hp) := hF hp
  exact ⟨hF, punctualSocleAtLength_of_dualLine K hp hDual⟩

/-- Maximal-local dual lines suffice for both conclusions of the Haiman
induction. Each punctual fibre inherits the corresponding perfect pairing. -/
theorem isospectralFlat_and_punctualSocle_of_orderedNestedLocalDualComparison
    (h : OrderedNestedLocalDualComparison K) :
    (∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert K hn)) ∧
      punctualOrderedFiberSocleOne K := by
  apply isospectralFlat_and_punctualSocle_induction K
  intro k hk hFlat hSocle hRg
  have hDual := h k hk hFlat hSocle hRg
  have hF (hn : 0 < k + 2) : Flat (isospectralToHilbert K hn) :=
    isospectralToHilbert_flat_of_localizedDualExt_vanishing K hn hDual.positive_zero
  let hp : 0 < k + 2 := by omega
  let : Flat (isospectralToHilbert K hp) := hF hp
  exact ⟨hF, punctualSocleAtLength_of_localDualLine K hp hDual⟩

end QtSelection.Geometry.Character
