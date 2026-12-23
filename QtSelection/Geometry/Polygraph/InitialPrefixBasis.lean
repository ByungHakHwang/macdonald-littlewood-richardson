import QtSelection.Geometry.Polygraph.InitialHomogeneousBasis
import QtSelection.Geometry.Polygraph.InitialPrefixIdeal

/-!
# The first common homogeneous basis step for the ordered arrangement ideals
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix)

variable (K : Type*) [Field K] (n : ℕ) (κ : Type*) [Fintype κ]

local notation "W" => CoordinateRing K (Fin n) κ
local notation "V" => VerticalRing K (Fin n)
local notation "A" => CoordinateRing K (Unit ⊕ Fin n) κ
local notation "Vlarge" => VerticalRing K (Unit ⊕ Fin n)
local notation "J" => initialArrangementIdeal K (Fin n) κ
local notation "Q" => (A ⧸ J)

variable {β : Type*}

/-- The reduced arranged ideal as an ideal of the actual initial quotient. -/
def initialPrefixQuotientIdeal (m r : ℕ) (added : Finset κ) : Ideal Q :=
  Ideal.map (Ideal.Quotient.mk J)
    ((arrangementIdeal K (Unit ⊕ Fin n) κ m (initialOriginalPrefix n r) added) ⊔ J).radical

/-- The first basis is compatible with the actual radical sums of the
initial cut and all arranged ideals with positive original prefix. -/
theorem initialArrangementBasis_spans_reduced_prefix (b : Module.Basis β V W)
    (m r : ℕ) (hr : 0 < r)
    (added : Finset κ) (s : Set β)
    (hs : (arrangementIdeal K (Fin n) κ (m - 1) (labelPrefix n (r - 1)) added :
      Submodule W W).restrictScalars V = Submodule.span V (b '' s)) :
    (initialPrefixQuotientIdeal K n κ m r added).restrictScalars Vlarge =
      Submodule.span Vlarge (initialArrangementBasis K (Fin n) κ b '' s) := by
  rw [initialPrefixQuotientIdeal, radical_sup_initialArrangementIdeal_eq_commonPrefix n K κ m r hr added]
  exact initialArrangementBasis_spans_commonArrangement K (Fin n) κ m
    (labelPrefix n (r - 1)) added b s hs

/-- Haiman's first step preserves the common basis and homogeneous
representatives of its vectors. -/
theorem exists_initialHomogeneousCommonBasis
    (b : Module.Basis β V W) (degree : β → ℕ) (weight : Bool → ℕ)
    (hB : ∀ (m r : ℕ) (added : Finset κ), ∃ s : Set β,
      (arrangementIdeal K (Fin n) κ m (labelPrefix n r) added : Submodule W W).restrictScalars V =
        Submodule.span V (b '' s))
    (hDegree : ∀ i, coordinateRingHomogeneousComponent K (Fin n) κ weight (degree i) (b i) = b i) :
    ∃ B : Module.Basis β Vlarge Q,
      (∀ (m r : ℕ) (_ : 0 < r) (added : Finset κ), ∃ s : Set β,
        (initialPrefixQuotientIdeal K n κ m r added).restrictScalars Vlarge =
          Submodule.span Vlarge (B '' s)) ∧
      ∀ i, ∃ p : AmbientRing K (Unit ⊕ Fin n) κ,
        p.IsWeightedHomogeneous (ambientAxisWeight (Unit ⊕ Fin n) κ weight) (degree i) ∧
        Ideal.Quotient.mk J (Ideal.Quotient.mk (relations K (Unit ⊕ Fin n) κ) p) = B i := by
  refine ⟨initialArrangementBasis K (Fin n) κ b, ?_, ?_⟩
  · intro m r hr added
    obtain ⟨s, hs⟩ := hB (m - 1) (r - 1) added
    exact ⟨s, initialArrangementBasis_spans_reduced_prefix K n κ b m r hr added s hs⟩
  · intro i
    exact initialArrangementBasis_exists_homogeneousRepresentative K (Fin n) κ weight
      (degree i) b i (hDegree i)

end QtSelection.Geometry.Polygraph
