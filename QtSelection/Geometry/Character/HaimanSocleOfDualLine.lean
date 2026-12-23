import QtSelection.Geometry.Canonical.AffineDualBaseChange
import QtSelection.Geometry.Character.HaimanPairingOfFlat

/-!
# The relative dual line and the punctual socle

For a finite flat isospectral projection, a relative dual line on the
ordered Ferrers charts gives the one-dimensional punctual socles used in
Haiman's induction for perfect alternation. This base-change argument takes
place on the actual coordinate rings of the fibres.
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.Character

open Canonical Column MonomialChart.Atlas MonomialChart.Representable

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

/-- The affine form of the relative dualizing sheaf being a line bundle
on all positive-length ordered Ferrers charts. The dual action comes from
multiplication in the ordered coordinate ring. -/
def reducedOrderedChartDualLines : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (D : FerrersIndex.{u} n),
    Module.Flat (reducedOrderedChartRing K D)
      (affineAlgebraDual (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)) ∧
    ∀ p : PrimeSpectrum (reducedOrderedChartRing K D),
      Module.rankAtStalk
        (affineAlgebraDual (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)) p = 1

section Punctual

variable {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)
variable [Flat (isospectralToHilbert K hn)]
variable (T : Type u) [Field T] [Algebra K T]
variable [Algebra (CoordinateRing K (ferrersWords D)) T]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) T]

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing K D
local notation "Dual" => affineAlgebraDual Chart Reduced
local notation "Fiber" => orderedChartFiberRing K D T
local notation "f" => IsScalarTower.toAlgHom K Chart T

/-- The relative dual line trivializes on every actual punctual ordered
fibre, over any field extension, and yields its one-dimensional socle. -/
theorem orderedChartPunctualFiberSocle_finrank_one_of_dualLine
    [Module.Flat Reduced Dual]
    (hRank : ∀ p : PrimeSpectrum Reduced, Module.rankAtStalk Dual p = 1)
    (c : T × T)
    (hCycle : (pointOfHom f).cycleForm = orderedPointForm (fun _ : OrderedLabel.{u} n ↦ c)) :
    Module.finrank T (orderedChartPunctualFiberSocle K T D hn c hCycle) = 1 := by
  let : Module.Finite Chart Reduced := reducedOrderedChartRing_finite K D hn
  let : Module.Flat Chart Reduced := reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K D hn
  let : Algebra.FiniteType K Chart := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing Chart := Algebra.FiniteType.isNoetherianRing K Chart
  let : Module.FinitePresentation Chart Reduced := Module.finitePresentation_of_finite Chart Reduced
  let : Module.Projective Chart Reduced := Module.Flat.projective_of_finitePresentation
  let : Module.Finite Chart Dual := Module.Finite.equiv (AffineCoinduced.linearEquiv Chart Reduced Chart).symm
  let : Module.Finite Reduced Dual := Module.Finite.of_restrictScalars_finite Chart Reduced Dual
  let : IsLocalRing Fiber := orderedChartPunctualFiberRing_isLocalRing K T D hn c hCycle
  let : Module.Finite T Fiber := orderedChartFiberRing_finite K D T hn
  obtain ⟨e⟩ := affineAlgebraDual_nonempty_equiv_of_local_baseChange Chart Reduced T (hRank _)
  have hp := splittingProductPairing_bijective_of_affineAlgebraDual_equiv T Fiber e
  have hResidue := orderedChartPunctualFiberRing_exists_scalar_sub_mem_maximalIdeal K T D hn c hCycle
  exact ((splittingProductPairing_bijective_iff_socle (e 1).eval hResidue).mp hp).1

end Punctual

/-- The relative dual lines on the actual finite flat ordered charts give
the punctual socle premise of perfect alternation. -/
theorem punctualOrderedFiberSocleOne_of_reducedOrderedChartDualLines
    (hFlat : ∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert K hn))
    (hDual : reducedOrderedChartDualLines K) : punctualOrderedFiberSocleOne K := by
  intro n D _ _ hn c hCycle
  let : Flat (isospectralToHilbert K hn) := hFlat n hn
  let : Module.Flat (reducedOrderedChartRing K D)
      (affineAlgebraDual (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)) :=
    (hDual n hn D).1
  exact orderedChartPunctualFiberSocle_finrank_one_of_dualLine K D hn K (hDual n hn D).2 c hCycle

end QtSelection.Geometry.Character
