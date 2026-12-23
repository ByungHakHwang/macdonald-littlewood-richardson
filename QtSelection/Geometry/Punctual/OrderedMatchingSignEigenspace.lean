import QtSelection.Geometry.Punctual.OrderedChartSignFrame
import QtSelection.Geometry.Punctual.SignQuotientEigenspace

/-!
# The actual sign eigenspace of the ordered matching quotient
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u


variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m)

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
local notation "I" => orderedChartMatchingIdeal K D E L R
private abbrev matchingPermutationGroup (_ : Type u) (n m : ℕ) :=
  Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m)
local notation "G" => matchingPermutationGroup K n m

attribute [local instance] QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputCommRing
  QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputAlgebra

/-- Independent input relabelings induce algebra automorphisms of the actual matching quotient. -/
def orderedChartMatchingQuotientRelabel (g : G) : (U ⧸ I) ≃ₐ[R] (U ⧸ I) :=
  Ideal.quotientEquivAlg I I (orderedChartMatchingRelabel K D E R hn hm g.1 g.2)
    (orderedChartMatchingIdeal_map_relabel K D E L R hn hm g.1 g.2).symm

@[simp]
theorem orderedChartMatchingQuotientRelabel_mk (g : G) (x : U) :
    orderedChartMatchingQuotientRelabel K D E L R hn hm g (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk I (orderedChartMatchingRelabel K D E R hn hm g.1 g.2 x) := rfl

/-- The two input blocks contribute the product of their ordinary signs. -/
def orderedMatchingBlockSign {ι κ : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (g : Equiv.Perm ι × Equiv.Perm κ) : R :=
  ((Equiv.Perm.sign g.1 : ℤ) : R) * ((Equiv.Perm.sign g.2 : ℤ) : R)

/-- The sign eigenspace of the two input label actions in the actual matching quotient. -/
def orderedChartMatchingQuotientSignSpace : Submodule R (U ⧸ I) :=
  SignIdeal.commonCharacterEigenspace
    (fun g : G ↦ (orderedChartMatchingQuotientRelabel K D E L R hn hm g).toLinearMap)
    (orderedMatchingBlockSign R)

variable [CharZero K] [Algebra K R]

end QtSelection.Geometry.MonomialChart.Atlas
