import QtSelection.Geometry.MonomialChart.Atlas.PrincipalOpen
import QtSelection.Geometry.MonomialChart.Representable.Transition
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Gluing

/-!
# The scheme charts for finite plane subschemes

A pairwise overlap is the spectrum of the first chart ring localized at
the determinant of the proposed second basis. Its morphism into either
chart is a principal open immersion.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : Type u) [CommRing S]

/-- The scheme representing quotients with the prescribed monomial basis. -/
abbrev chart (w : ι → ℕ × ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (CoordinateRing S w))

/-- The chart is a scheme over the coefficient ring. -/
def chartToBase (w : ι → ℕ × ℕ) : chart S w ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (algebraMap S (CoordinateRing S w)))

/-- The scheme of pairs of monomial bases, initially written in the first basis. -/
abbrev overlap (w v : ι → ℕ × ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (OverlapRing S w v))

/-- The inclusion of the overlap in its first chart. -/
def inclusion (w v : ι → ℕ × ℕ) : overlap S w v ⟶ chart S w :=
  Spec.map (CommRingCat.ofHom (overlapInclusion S w v).toRingHom)

instance inclusion_isOpenImmersion (w v : ι → ℕ × ℕ) : IsOpenImmersion (inclusion S w v) := by
  unfold inclusion
  change IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing S w) (OverlapRing S w v))))
  infer_instance

theorem inclusion_opensRange (w v : ι → ℕ × ℕ) :
    (inclusion S w v).opensRange = PrimeSpectrum.basicOpen (overlapDeterminant S w v) :=
  Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (CoordinateRing S w))
    (overlapDeterminant S w v)

/-- The transition from the overlap in the first chart to that in the second. -/
def transition (w v : ι → ℕ × ℕ) : overlap S w v ⟶ overlap S v w :=
  Spec.map (CommRingCat.ofHom (changeOverlapChart S w v).toRingHom)

/-- The morphism into the second chart reads its coordinates in the second basis. -/
theorem transition_comp_inclusion (w v : ι → ℕ × ℕ) :
    transition S w v ≫ inclusion S v w =
      Spec.map (CommRingCat.ofHom (otherChartOnOverlap S w v).toRingHom) := by
  unfold transition inclusion
  rw [spec_algHom_comp, changeOverlapChart_comp_inclusion]

/-- Transition commutes with the structural map to the original base. -/
theorem transition_over_base (w v : ι → ℕ × ℕ) :
    transition S w v ≫ inclusion S v w ≫ chartToBase S v =
      inclusion S w v ≫ chartToBase S w := by
  rw [← Category.assoc, transition_comp_inclusion]
  exact (spec_algHom_comp_algebraMap (otherChartOnOverlap S w v)).trans
    (spec_algHom_comp_algebraMap (overlapInclusion S w v)).symm

@[simp] theorem transition_self (w : ι → ℕ × ℕ) :
    transition S w w = 𝟙 (overlap S w w) := by
  unfold transition
  rw [changeOverlapChart_self]
  exact Spec.map_id _

instance inclusion_self_isIso (w : ι → ℕ × ℕ) : IsIso (inclusion S w w) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  rw [inclusion_opensRange, overlapDeterminant_self]
  exact PrimeSpectrum.basicOpen_one

end QtSelection.Geometry.MonomialChart.Atlas
