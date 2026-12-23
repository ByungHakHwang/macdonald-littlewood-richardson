import QtSelection.Geometry.Character.HaimanFerrersProjective
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AbsoluteStalkRank
import QtSelection.Geometry.Punctual.LocalizationBaseChangeStalk

/-!
# Cotangent ranks on the localized ordinary half of the Haiman diagram
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits KaehlerDifferential

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ}
  (E : FerrersIndex.{u} ((k + 1) + 1))

local notation "A" => CoordinateRing K (ferrersWords E)
local notation "G" => ferrersLargerUniversalFamily K E

variable (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsPrime]

local notation "T" => Localization.AtPrime p
local notation "r" => Spec.algebraMap A T
local notation "p₂" => nestedHilbertSecondProjection K (k + 1) ((k + 1) + 1)
local notation "z" => r ≫ ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
local notation "N" => haimanFerrersOrdinary K E T
local notation "π₀" => nestedHilbertToBase K (k + 1) ((k + 1) + 1)
local notation "j" => pullback.snd (z) p₂

omit [Algebra ℚ K] in
/-- Each localized ordinary stalk is the same stalk as that of its
image in the actual ordinary nested Hilbert scheme. -/
theorem haimanFerrersOrdinary_isIso_stalkMap_atPrime (x : N) : IsIso ((j).stalkMap x) := by
  let e := haimanFerrersOrdinaryIso K E T
  let m := pullback.snd r (fixedLargerNestedToBase K A G)
  let l := fixedLargerNestedToNested K A G
  have hj : e.hom ≫ m ≫ l = j := haimanFerrersOrdinaryIso_hom_toNested K E T
  rw [← hj, Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp]
  let : IsIso (m.stalkMap (e.hom x)) :=
    isIso_stalkMap_pullback_localization (fixedLargerNestedToBase K A G) p.primeCompl (e.hom x)
  infer_instance

/-- Localization of the coefficient ring preserves the absolute
cotangent rank of the ordinary nested incidence. -/
theorem haimanFerrersOrdinaryAbsStalkKaehler_finrank (x : N) :
    structureStalkCotangentRank ((j) ≫ (π₀)) x = 2 * ((k + 1) + 1) := by
  let : IsIso ((j).stalkMap x) := haimanFerrersOrdinary_isIso_stalkMap_atPrime K E p x
  rw [structureStalkCotangentRank_comp_of_isIso (π₀) (j) x
    (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial)]
  exact nestedHilbertStructureStalkCotangentRank K (n := k + 1) (Nat.succ_pos k) (j x)

end QtSelection.Geometry.Character
