import QtSelection.Algebra.RegularLocalSelfInjectiveDimension
import QtSelection.Geometry.Canonical.AffineCoinductionInjectiveDimension
import QtSelection.Geometry.Character.HaimanSocleOfDualLine
import QtSelection.Geometry.Character.HaimanFerrersRegularLocal
import QtSelection.Geometry.MonomialChart.Atlas.PlaneDimension

/-!
# The Gorenstein self-injective dimension bound on the isospectral scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open Canonical Column MonomialChart.Atlas MonomialChart.Representable
open QtSelection.Algebra

universe u

attribute [-instance] OreLocalization.instAddCommGroup

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Ordered" => reducedOrderedChartRing K D

include hn

private theorem ferrersChart_selfModule_hasInjectiveDimensionLE :
    HasInjectiveDimensionLE (ModuleCat.of Chart Chart) (2 * n) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : Algebra.FiniteType K Chart := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing Chart := Algebra.FiniteType.isNoetherianRing K Chart
  apply (ModuleCat.hasInjectiveDimensionLE_iff_forall_primeSpectrum _ _).2
  intro q
  let A := Localization.AtPrime q.asIdeal
  let : IsRegularLocalRing A := haimanFerrersCoefficient_isRegularLocalRing K D q.asIdeal
  have hDim : ringKrullDim A ≤ ((2 * n : ℕ) : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal A,
      ← ringKrullDim_ferrersChart_eq K hn D]
    exact Ideal.height_le_ringKrullDim_of_isPrime
  let : HasInjectiveDimensionLE (ModuleCat.of A A) (2 * n) :=
    hasInjectiveDimensionLE_self_of_isRegularLocalRing _ hDim
  exact hasInjectiveDimensionLT_of_iso (localizedSelfModuleIso Chart q.asIdeal.primeCompl).symm (2 * n + 1)

variable [Flat (isospectralToHilbert K hn)]

/-- The ordered Ferrers chart has finite self-injective dimension. The
perfect alternating pairing identifies its self-module with coextension
of the regular Hilbert chart's self-module. -/
theorem reducedOrderedChart_selfModule_hasInjectiveDimensionLE
    (hSocle : punctualOrderedFiberSocleOne K) :
    HasInjectiveDimensionLE (ModuleCat.of Ordered Ordered) (2 * n) := by
  let : Module.Finite Chart Ordered := reducedOrderedChartRing_finite K D hn
  let : Module.Flat Chart Ordered := reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K D hn
  let : Algebra.FiniteType K Chart := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing Chart := Algebra.FiniteType.isNoetherianRing K Chart
  let : Module.FinitePresentation Chart Ordered := Module.finitePresentation_of_finite Chart Ordered
  let : Module.Projective Chart Ordered := Module.Flat.projective_of_finitePresentation
  let : HasInjectiveDimensionLE (ModuleCat.of Chart Chart) (2 * n) :=
    ferrersChart_selfModule_hasInjectiveDimensionLE K D hn
  obtain ⟨τ, ⟨_, hPerfect⟩, _⟩ := reducedOrderedChart_existsUnique_perfect_alternate_of_flat_of_socle K D hn hSocle
  exact hasInjectiveDimensionLE_affineAlgebra_self_of_dualEquiv Chart Ordered (2 * n)
    (affineAlgebraDualEquivOfPerfectPairing Chart Ordered τ hPerfect)

/-- The actual prime localization of the ordered chart has finite
self-injective dimension. -/
theorem reducedOrderedChart_atPrime_selfModule_hasInjectiveDimensionLE
    (hSocle : punctualOrderedFiberSocleOne K) (q : Ideal Ordered) [q.IsPrime] :
    HasInjectiveDimensionLE (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q)) (2 * n) := by
  let : Module.Finite Chart Ordered := reducedOrderedChartRing_finite K D hn
  let : Algebra.FiniteType K Chart := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing Chart := Algebra.FiniteType.isNoetherianRing K Chart
  let : IsNoetherianRing Ordered := IsNoetherianRing.of_finite Chart Ordered
  let : HasInjectiveDimensionLE (ModuleCat.of Ordered Ordered) (2 * n) :=
    reducedOrderedChart_selfModule_hasInjectiveDimensionLE K D hn hSocle
  exact hasInjectiveDimensionLE_localizedSelfModule Ordered (2 * n) q.primeCompl

/-- Every actual isospectral stalk is Noetherian and has finite
self-injective dimension, the local Gorenstein condition. -/
theorem isospectralScheme_stalk_noetherian_and_selfModule_hasInjectiveDimensionLE
    (hSocle : punctualOrderedFiberSocleOne K) (x : isospectralHilbertScheme K hn) :
    let R := ((isospectralHilbertScheme K hn).presheaf.stalk x)
    IsNoetherianRing R ∧ HasInjectiveDimensionLE (ModuleCat.of R R) (2 * n) := by
  let X := isospectralHilbertScheme K hn
  let f := isospectralToHilbert K hn
  let : IsLocallyNoetherian (ferrersScheme K hn) :=
    LocallyOfFiniteType.isLocallyNoetherian (ferrersToBase K hn)
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine ⟨inferInstance, ?_⟩
  let cover := (glueData K ferrersWords (ferrersWords_hasOne hn)).openCover
  obtain ⟨E, p, hp⟩ := cover.exists_eq (f x)
  change FerrersIndex.{u} n at E
  change ferrersChartInclusion K hn E p = f x at hp
  let j := isospectralChartInclusion K hn E
  obtain ⟨q, hq, _⟩ := Scheme.exists_preimage_of_isPullback
    (isospectralChartInclusion_isPullback K hn E) x p hp.symm
  change j q = x at hq
  rw [← hq]
  let B := reducedOrderedChartRing K E
  let : IsIso (j.stalkMap q) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 q
  let e := (asIso (j.stalkMap q) ≪≫ Spec.stalkIso (CommRingCat.of B) q).commRingCatIsoToRingEquiv
  let Rx := X.presheaf.stalk (j q)
  let Bq := Localization.AtPrime q.asIdeal
  let M := ModuleCat.of Rx Rx
  let N := ModuleCat.of Bq Bq
  exact (ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv (M := M) (N := N)
    e e.toSemilinearEquiv (2 * n)).2
      (reducedOrderedChart_atPrime_selfModule_hasInjectiveDimensionLE K E hn hSocle q.asIdeal)

end QtSelection.Geometry.Character
