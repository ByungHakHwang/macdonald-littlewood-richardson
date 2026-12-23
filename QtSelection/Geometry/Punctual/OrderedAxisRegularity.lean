import QtSelection.Geometry.Character.KoszulGlobalExpectedHeight
import QtSelection.Geometry.Punctual.AffineAltitude
import QtSelection.Geometry.Punctual.OrderedAxisDimension
import QtSelection.Geometry.Punctual.OrderedChartGeometricDomain
import QtSelection.Geometry.Punctual.SmoothStalkDepth

/-!
# Regularity of the two coordinate-axis cuts on the isospectral Hilbert scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory RingTheory.Sequence

namespace QtSelection.Geometry.MonomialChart.Atlas

open Punctual Representable

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "C" => CoordinateRing K (ferrersWords D)
local notation "A" => reducedOrderedChartRing K D

local instance : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
local instance : Infinite K := Infinite.of_injective (fun i : ℕ ↦ (i : K)) Nat.cast_injective

/-- The coordinate equations in their standard label order. -/
abbrev orderedChartAxisEquation (axis : Bool) (i : Fin n) : A :=
  orderedChartAxisCoordinate K D axis (ULift.up i)

omit [Algebra ℚ K] in
theorem orderedChartAxisIdeal_eq_ofList (axis : Bool) :
    orderedChartAxisIdeal K D axis = Ideal.ofList (List.ofFn (orderedChartAxisEquation K D axis)) := by
  apply congrArg Ideal.span
  ext x
  change x ∈ Set.range (orderedChartAxisCoordinate K D axis) ↔
    x ∈ List.ofFn (orderedChartAxisEquation K D axis)
  rw [List.mem_ofFn' (orderedChartAxisEquation K D axis)]
  constructor
  · rintro ⟨⟨i⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨ULift.up i, rfl⟩

include hn

/-- Flatness over the smooth Hilbert chart gives Cohen–Macaulayness at every
prime localization of the actual reduced ordered chart. -/
theorem reducedOrderedChart_atPrime_depth_eq_dim_of_flat [Module.Flat C A]
    (P : Ideal A) [P.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) :
      WithBot ℕ∞) = ringKrullDim (Localization.AtPrime P) := by
  let : Module.Finite C A := reducedOrderedChartRing_finite K D hn
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing K C
  let : IsNoetherianRing A := IsNoetherianRing.of_finite C A
  let b := ferrersToBase K hn
  let : IsLocallyNoetherian (ferrersScheme K hn) := LocallyOfFiniteType.isLocallyNoetherian b
  let c := ferrersChartInclusion K hn D
  let p := P.under C
  exact QtSelection.Algebra.localDepth_atPrime_eq_ringKrullDim_of_flat_quasiFinite (R := C) P
    (atPrime_depth_eq_ringKrullDim_of_openAffine c p
      (stalk_depth_eq_ringKrullDim_of_smooth b (c ⟨p, inferInstance⟩)))

/-- The actual (n) axis equations cut in their expected height. -/
theorem orderedChartAxisIdeal_expectedHeight (axis : Bool) :
    (n : ℕ∞) ≤ (orderedChartAxisIdeal K D axis).height := by
  let : IsDomain A := reducedOrderedChartRing_isDomain_overField K hn D
  let : Algebra K A := ((algebraMap C A).comp (algebraMap K C)).toAlgebra
  let : IsScalarTower K C A := IsScalarTower.of_algebraMap_eq fun k : K ↦
    show algebraMap K A k = algebraMap C A (algebraMap K C k) from rfl
  let : Module.Finite C A := reducedOrderedChartRing_finite K D hn
  let : Algebra.FiniteType K A := Algebra.FiniteType.trans (S := C) inferInstance inferInstance
  apply nat_le_height_of_ringKrullDim_quotient_le K A (orderedChartAxisIdeal K D axis) n n
  · rw [reducedOrderedChartRing_ringKrullDim_overField K hn D, two_mul]
  · exact ringKrullDim_orderedChartAxisQuotient_le K D hn axis

/-- After localizing at any point of the axis locus, the actual ordered
coordinate axes define a regular sequence under flatness of the chart. -/
theorem orderedChartAxisEquation_isRegular_atPrime_of_flat [Module.Flat C A]
    (axis : Bool) (P : Ideal A) [P.IsPrime] (hP : orderedChartAxisIdeal K D axis ≤ P) :
    IsRegular (Localization.AtPrime P) ((List.ofFn (orderedChartAxisEquation K D axis)).map
      (algebraMap A (Localization.AtPrime P))) := by
  let : Module.Finite C A := reducedOrderedChartRing_finite K D hn
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing K C
  let : IsNoetherianRing A := IsNoetherianRing.of_finite C A
  let : Algebra K A := ((algebraMap C A).comp (algebraMap K C)).toAlgebra
  apply QtSelection.Algebra.isRegular_atPrime_of_length_le_height_of_localDepth_eq_krullDim
    (K := K) (List.ofFn (orderedChartAxisEquation K D axis)) P
  · rwa [← orderedChartAxisIdeal_eq_ofList]
  · rw [List.length_ofFn, ← orderedChartAxisIdeal_eq_ofList]
    exact orderedChartAxisIdeal_expectedHeight K D hn axis
  · intro p _
    exact reducedOrderedChart_atPrime_depth_eq_dim_of_flat K D hn p

end QtSelection.Geometry.MonomialChart.Atlas
