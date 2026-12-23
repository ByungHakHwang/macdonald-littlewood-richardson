import QtSelection.Geometry.Character.MonomialAxisTor

/-!
# The canonical specialization map in the equivariant Tor comparison
-/

noncomputable section

open RingTheory.Sequence

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev labels (n : ℕ) : Type := OrderedLabel.{0} n
local notation "A" => monomialChartLocalRing K μ
local notation "B" => monomialOrderedLocalRing K μ
local notation "eqs" => monomialAxisLocalEquations K μ

/-- The isomorphism in the equivariant comparison is the canonical Tor isomorphism. -/
theorem monomialAxisLocalTorComparisonAtLabel_val [Module.Projective A B]
    (hμ : 0 < μ.card) (axis : Bool) (ha : IsWeaklyRegular B (List.ofFn (eqs axis)))
    (p : ℕ) (σ : Equiv.Perm (labels μ.card)) :
    (monomialAxisLocalTorComparisonAtLabel K μ hμ axis ha p σ).val =
      monomialAxisLocalTorIso K μ axis ha p := rfl

end QtSelection.Geometry.Character
