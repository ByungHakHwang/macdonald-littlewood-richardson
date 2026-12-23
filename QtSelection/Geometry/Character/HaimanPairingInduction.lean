import QtSelection.Geometry.Character.PunctualFiberSoclePairing
import QtSelection.Geometry.Punctual.SupportInduction

/-!
# Induction for perfect alternation at geometric Hilbert points

Perfectness in all geometric Ferrers chart fibres follows from the socle
criterion at punctual points and a transfer over binary disjoint unions.
The transfer is stated on the actual ordered rings at the embedded families.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open Column CycleForm MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

variable (K : Type u) [Field K]

/-- The unique descended alternating functional is perfect on this chart's
geometric ordered fibre. -/
def orderedChartPointAlternationPerfect {n : ℕ} (D : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords D)) K] (hn : 0 < n) : Prop :=
  ∃! a : reducedOrderedChartRing K D →ₗ[CoordinateRing K (ferrersWords D)] CoordinateRing K (ferrersWords D),
    a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D ∧
      Function.Bijective (splittingProductPairing (orderedChartFiberAlternate K D K a))

/-- The ordered determinant pairing of a geometric plane family is perfect
in every Ferrers chart realizing the embedded family. -/
def planeFamilyOrderedAlternationPerfect {n : ℕ} (F : AffineFamily PlaneVar K n) : Prop :=
  ∀ (hn : 0 < n) (D : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords D)) K] [IsScalarTower K (CoordinateRing K (ferrersWords D)) K],
    chartAffineFamily (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) K)
      (by simp : Fintype.card (OrderedLabel.{u} n) = n) = F →
    orderedChartPointAlternationPerfect K D hn

variable [Algebra ℚ K]

/-- The condition that every actual punctual geometric fibre has a one-dimensional socle. -/
def punctualOrderedFiberSocleOne : Prop :=
  ∀ (n : ℕ) (D : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords D)) K] [IsScalarTower K (CoordinateRing K (ferrersWords D)) K]
    (hn : 0 < n) (c : K × K)
    (hCycle : (pointOfHom (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) K)).cycleForm =
      orderedPointForm (fun _ : OrderedLabel.{u} n ↦ c)),
    Module.finrank K (orderedChartPunctualFiberSocle K K D hn c hCycle) = 1

omit [Algebra ℚ K] in
/-- A disjoint-union transfer for the perfect pairings. One block is punctual
and its centre is disjoint from the labels of the complementary block. -/
def orderedAlternationDisjointTransfer : Prop :=
  ∀ (r s : ℕ) (_ : 0 < r) (_ : 0 < s) (G : AffineFamily PlaneVar K r) (H : AffineFamily PlaneVar K s)
    (hCop : IsCoprime G.ideal H.ideal) (c : K × K) (q : OrderedLabel.{u} s → K × K),
    planeFamilyForm G = orderedPointForm (fun _ : OrderedLabel.{u} r ↦ c) →
    planeFamilyForm H = orderedPointForm q → (∀ j, c ≠ q j) →
    planeFamilyOrderedAlternationPerfect K G → planeFamilyOrderedAlternationPerfect K H →
    planeFamilyOrderedAlternationPerfect K (G.disjointUnion H hCop)

variable [IsAlgClosed K]

/-- The punctual socle criterion and a binary disjoint-union transfer suffice
for perfect alternation at every positive-length geometric plane family. -/
theorem planeFamily_orderedAlternation_perfect_of_socle_and_disjointTransfer
    (hSocle : punctualOrderedFiberSocleOne K) (hTransfer : orderedAlternationDisjointTransfer K)
    (n : ℕ) (hn : 0 < n) (F : AffineFamily PlaneVar K n) :
    planeFamilyOrderedAlternationPerfect K F := by
  refine planeFamily_punctual_disjoint_induction
    (fun _ G ↦ planeFamilyOrderedAlternationPerfect K G) ?_ hTransfer n hn F
  intro m hm G c hG h D _ _ hFamily
  have hCycle :
      (pointOfHom (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) K)).cycleForm =
        orderedPointForm (fun _ : OrderedLabel.{u} m ↦ c) := by
    rw [← planeFamilyForm_chartAffineFamily, hFamily]
    exact hG
  exact (orderedChartPunctualFiber_existsUnique_perfectAlternate_iff_socle_isAlgClosed K D h c hCycle).mpr
    (hSocle m D h c hCycle)

/-- The family-level induction gives the exact perfectness statement on any
geometric Ferrers chart fibre. -/
theorem orderedChartPointAlternationPerfect_of_socle_and_disjointTransfer
    (hSocle : punctualOrderedFiberSocleOne K) (hTransfer : orderedAlternationDisjointTransfer K)
    {n : ℕ} (D : FerrersIndex.{u} n)
    [Algebra (CoordinateRing K (ferrersWords D)) K] [IsScalarTower K (CoordinateRing K (ferrersWords D)) K]
    (hn : 0 < n) : orderedChartPointAlternationPerfect K D hn := by
  let F : AffineFamily PlaneVar K n :=
    chartAffineFamily (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) K) (by simp)
  exact planeFamily_orderedAlternation_perfect_of_socle_and_disjointTransfer K hSocle hTransfer n hn F hn D rfl

end QtSelection.Geometry.Character
