import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.FullInvariantLift
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.FullScalarKernel
import Mathlib.RingTheory.Invariant.Basic

/-!
# The ordered Ferrers chart is an open quotient by label permutations
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Pointwise

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

set_option backward.isDefEq.respectTransparency false

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Ordered" => reducedOrderedChartRing S D
local notation "OrderedSpec" => Spec (CommRingCat.of Ordered)

@[instance_reducible]
private def chartLabelMulSemiringAction (hn : 0 < n) :
    MulSemiringAction (Equiv.Perm (OrderedLabel.{u} n)) Ordered where
  smul σ x := reducedOrderedChartFullRelabelAction S D hn σ x
  one_smul x := DFunLike.congr_fun (map_one (reducedOrderedChartFullRelabelAction S D hn)) x
  mul_smul σ τ x := DFunLike.congr_fun (map_mul (reducedOrderedChartFullRelabelAction S D hn) σ τ) x
  smul_zero σ := map_zero (reducedOrderedChartFullRelabelAction S D hn σ)
  smul_add σ := map_add (reducedOrderedChartFullRelabelAction S D hn σ)
  smul_one σ := map_one (reducedOrderedChartFullRelabelAction S D hn σ)
  smul_mul σ := map_mul (reducedOrderedChartFullRelabelAction S D hn σ)

/-- Relabelling does not change the underlying Hilbert-chart point. -/
theorem reducedOrderedChartToChart_relabel_apply
    (σ : Equiv.Perm (OrderedLabel.{u} n)) (p : OrderedSpec) :
    reducedOrderedChartToChart S D
        (Spec.map (CommRingCat.ofHom (reducedOrderedChartRelabel S D σ).toRingHom) p) =
      reducedOrderedChartToChart S D p := by
  rw [reducedOrderedChartToChart_eq]
  change PrimeSpectrum.comap (algebraMap Chart Ordered)
      (PrimeSpectrum.comap (reducedOrderedChartRelabel S D σ).toRingHom p) =
    PrimeSpectrum.comap (algebraMap Chart Ordered) p
  rw [← PrimeSpectrum.comap_comp_apply]
  exact congrArg (fun f : Chart →+* Ordered ↦ PrimeSpectrum.comap f (p : PrimeSpectrum Ordered))
    (reducedOrderedChartRelabel S D σ).comp_algebraMap

variable [Algebra ℚ S]

/-- The prime ideals of the ordered chart over a fixed Hilbert point form one label orbit. -/
theorem reducedOrderedChart_exists_relabel_of_toChart_eq (hn : 0 < n)
    (p q : OrderedSpec) (h : reducedOrderedChartToChart S D p = reducedOrderedChartToChart S D q) :
    ∃ σ : Equiv.Perm (OrderedLabel.{u} n),
      Spec.map (CommRingCat.ofHom (reducedOrderedChartRelabel S D σ).toRingHom) p = q := by
  let _ : MulSemiringAction (Equiv.Perm (OrderedLabel.{u} n)) Ordered := chartLabelMulSemiringAction S D hn
  let _ : SMulCommClass (Equiv.Perm (OrderedLabel.{u} n)) Chart Ordered :=
    ⟨fun σ a x ↦ (reducedOrderedChartRelabel S D σ).toLinearMap.map_smul a x⟩
  let _ : Algebra.IsInvariant Chart Ordered (Equiv.Perm (OrderedLabel.{u} n)) := by
    constructor
    intro x hx
    have hx' : x ∈ reducedOrderedChartFullInvariantSubalgebra S D hn :=
      (mem_fixedSubalgebra _).mpr hx
    rw [reducedOrderedChartFullInvariantSubalgebra_eq_bot] at hx'
    exact Algebra.mem_bot.mp hx'
  rw [reducedOrderedChartToChart_eq] at h
  have hpq : p.asIdeal.under Chart = q.asIdeal.under Chart := congrArg PrimeSpectrum.asIdeal h
  let _ : p.asIdeal.IsPrime := (p : PrimeSpectrum Ordered).isPrime
  let _ : q.asIdeal.IsPrime := (q : PrimeSpectrum Ordered).isPrime
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq Chart Ordered
    (Equiv.Perm (OrderedLabel.{u} n)) p.asIdeal q.asIdeal hpq
  refine ⟨σ⁻¹, PrimeSpectrum.ext ?_⟩
  change p.asIdeal.comap (reducedOrderedChartRelabel S D σ⁻¹).toRingHom = q.asIdeal
  rw [hσ]
  exact (Ideal.pointwise_smul_eq_comap (a := σ) (p.asIdeal : Ideal Ordered)).symm

/-- The reduced ordered chart projects openly to its Hilbert chart. -/
theorem reducedOrderedChartToChart_isOpenMap (hn : 0 < n) :
    IsOpenMap (reducedOrderedChartToChart S D) := by
  let f := reducedOrderedChartToChart S D
  let action (σ : Equiv.Perm (OrderedLabel.{u} n)) :=
    Spec.map (CommRingCat.ofHom (reducedOrderedChartRelabel S D σ).toRingHom)
  let _ : IsFinite f := MorphismProperty.of_isPullback (P := @IsFinite)
    (reducedOrderedChartInclusion_isPullback S hn D) inferInstance
  let _ : Surjective f := reducedOrderedChartToChart_surjective S D hn
  intro U hU
  change IsOpen (f '' U)
  have hSat : f ⁻¹' (f '' U) = ⋃ σ, action σ ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨q, hq, hpq⟩
      obtain ⟨σ, hσ⟩ := reducedOrderedChart_exists_relabel_of_toChart_eq S D hn p q hpq.symm
      apply Set.mem_iUnion.mpr
      exact ⟨σ, show action σ p ∈ U by rwa [show action σ p = q from hσ]⟩
    · intro hp
      obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hp
      exact ⟨action σ p, hσ, reducedOrderedChartToChart_relabel_apply S D σ p⟩
  have hOpenSat : IsOpen (f ⁻¹' (f '' U)) :=
    hSat ▸ isOpen_iUnion (fun σ ↦ hU.preimage (action σ).continuous)
  rw [← isClosed_compl_iff]
  have hClosed := f.isClosedMap _ (hOpenSat.isClosed_compl)
  rwa [← Set.preimage_compl, f.surjective.image_preimage] at hClosed

end QtSelection.Geometry.MonomialChart.Atlas
