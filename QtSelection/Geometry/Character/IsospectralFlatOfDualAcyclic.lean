import QtSelection.Geometry.Canonical.ProjectiveOfDualAcyclic
import QtSelection.Geometry.MonomialChart.Atlas.Smooth
import QtSelection.Geometry.Punctual.SmoothPointRegularParameters
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FiniteFreeCover

/-!
# Isospectral flatness from the affine derived dual

On a Ferrers chart, finite projective dimension and concentration of
the relative dual in degree zero can be checked after localization at
the maximal ideals. The resulting flatness descends to the actual
isospectral projection.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]
variable {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Ordered" => reducedOrderedChartRing K D

/-- The ordered chart module after localization at a maximal ideal of
the Hilbert chart. -/
abbrev localizedOrderedChartModule (p : Ideal Chart) [p.IsMaximal] : ModuleCat.{u} (Localization.AtPrime p) :=
  ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl Ordered)

/-- At every maximal ideal, a finite projective dimension bound and
vanishing of the localized affine dual's positive Ext groups. -/
def orderedChartLocalDualAcyclic : Prop :=
  ∀ (p : Ideal Chart) [p.IsMaximal], ∃ j : ℕ,
    HasProjectiveDimensionLE (localizedOrderedChartModule K D p) j ∧
      ∀ i : ℕ, Subsingleton (Ext (localizedOrderedChartModule K D p)
        (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) (i + 1))

omit [Algebra ℚ K] in
/-- The localized relative dual criterion implies flatness of the finite
ordered algebra on its actual Ferrers chart. -/
theorem reducedOrderedChartRing_flat_of_localDualAcyclic
    (hPositive : 0 < n) (h : orderedChartLocalDualAcyclic K D) : Module.Flat Chart Ordered := by
  let : Module.Finite Chart Ordered := reducedOrderedChartRing_finite K D hPositive
  let : Algebra.FiniteType K Chart := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing Chart := Algebra.FiniteType.isNoetherianRing K Chart
  apply Module.flat_of_localized_maximal
  intro p hp
  obtain ⟨j, hDim, hExt⟩ := h p
  let A := Localization.AtPrime p
  let M := localizedOrderedChartModule K D p
  let : Module.Finite A M := inferInstance
  let : Projective M := projective_of_ext_dual_acyclic A M j hDim hExt
  let : Module.Projective A M := M.projective_of_module_projective
  let : Module.Flat A M := inferInstance
  let : Module.Flat Chart A := IsLocalization.flat A p.primeCompl
  exact Module.Flat.trans Chart A M

/-- Applying the localized affine dual criterion on the Ferrers atlas
gives flatness of the actual isospectral Hilbert projection. -/
theorem isospectralToHilbert_flat_of_orderedChartLocalDualAcyclic
    (h : ∀ D : FerrersIndex.{u} n, orderedChartLocalDualAcyclic K D) :
    Flat (isospectralToHilbert K hn) :=
  isospectralToHilbert_flat_of_orderedChart_flat K hn fun D ↦
    reducedOrderedChartRing_flat_of_localDualAcyclic K D hn (h D)

/-- Over an algebraically closed field of characteristic zero, vanishing of
positive localized dual Ext suffices to prove flatness: smoothness of the
Ferrers charts supplies finite projective dimension at each maximal ideal. -/
theorem isospectralToHilbert_flat_of_localizedDualExt_vanishing [IsAlgClosed K]
    (h : ∀ (D : FerrersIndex.{u} n) (p : Ideal (CoordinateRing K (ferrersWords D)))
      [p.IsMaximal] (i : ℕ), Subsingleton (Ext (localizedOrderedChartModule K D p)
        (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) (i + 1))) :
    Flat (isospectralToHilbert K hn) := by
  apply isospectralToHilbert_flat_of_orderedChartLocalDualAcyclic K hn
  intro D p hMax
  let : Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D) :=
    reducedOrderedChartRing_finite K D hn
  obtain ⟨d, hDim⟩ := exists_hasProjectiveDimensionLE_at_maximal_of_smooth (K := K) p
    (localizedOrderedChartModule K D p)
  exact ⟨d, hDim, h D p⟩

end QtSelection.Geometry.Character
