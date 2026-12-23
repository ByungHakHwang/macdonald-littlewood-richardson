import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import QtSelection.Geometry.MonomialChart.Atlas.Separated
import QtSelection.Geometry.MonomialChart.Representable.AffineFamily

/-!
# Finite presentation of the Ferrers atlas

Each affine chart has finitely many matrix coordinates and equations. There
are finitely many Ferrers diagrams of a fixed colength, so their gluing is
quasi-compact as well as locally of finite presentation. The separatedness
of the structural morphism supplies the quasi-separatedness needed for
finite presentation.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart

namespace Representable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Type*) [CommRing S]

instance coordinateRing_finitePresentation (w : ι → ℕ × ℕ) :
    Algebra.FinitePresentation S (CoordinateRing S w) := by
  apply Algebra.FinitePresentation.quotient
  unfold equationIdeal
  exact Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))

end Representable

namespace Atlas

universe u

variable (S : Type u) [CommRing S] {ι : Type u} [Fintype ι] [DecidableEq ι]

instance chartToBase_locallyOfFinitePresentation (w : ι → ℕ × ℕ) :
    LocallyOfFinitePresentation (chartToBase S w) := by
  rw [chartToBase, LocallyOfFinitePresentation.SpecMap_iff]
  exact RingHom.finitePresentation_algebraMap.mpr
    (Representable.coordinateRing_finitePresentation S w)

variable {J : Type u} (words : J → ι → ℕ × ℕ)
  (hasOne : ∀ j, ∃ i, words j i = (0, 0))

set_option backward.isDefEq.respectTransparency.types false in
theorem gluedToBase_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (gluedToBase S words hasOne) := by
  let D := glueData S words hasOne
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFinitePresentation)
    (f := gluedToBase S words hasOne)
    D.openCover fun j ↦ ?_
  change LocallyOfFinitePresentation
    (chartInGlued S words hasOne j ≫ gluedToBase S words hasOne)
  rw [chartInGlued_comp_gluedToBase]
  infer_instance

theorem gluedToBase_quasiCompact [Finite J] : QuasiCompact (gluedToBase S words hasOne) := by
  have : CompactSpace (glued S words hasOne) := by
    rw [← isCompact_univ_iff]
    have hCover : ⋃ j : J, Set.range (chartInGlued S words hasOne j) = Set.univ :=
      Set.iUnion_eq_univ_iff.mpr fun x ↦ chartInGlued_jointly_surjective S words hasOne x
    rw [← hCover]
    exact isCompact_iUnion (fun j ↦ isCompact_range (chartInGlued S words hasOne j).continuous)
  exact quasiCompact_of_compactSpace (gluedToBase S words hasOne)

instance ferrersIndex_finite (n : ℕ) : Finite (FerrersIndex.{u} n) :=
  Finite.of_equiv (Nat.Partition n) (YoungDiagram.equivPartition.symm.trans Equiv.ulift.symm)

instance ferrersToBase_locallyOfFinitePresentation {n : ℕ} (hn : 0 < n) :
    LocallyOfFinitePresentation (ferrersToBase S hn) :=
  gluedToBase_locallyOfFinitePresentation S ferrersWords (ferrersWords_hasOne hn)

instance ferrersToBase_quasiCompact {n : ℕ} (hn : 0 < n) : QuasiCompact (ferrersToBase S hn) :=
  gluedToBase_quasiCompact S ferrersWords (ferrersWords_hasOne hn)

end Atlas

end QtSelection.Geometry.MonomialChart
