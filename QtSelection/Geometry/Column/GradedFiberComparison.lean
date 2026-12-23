import QtSelection.Geometry.Column.CoinvariantTrace
import QtSelection.Geometry.Column.VerticalPolynomial
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.GradedQuotient

/-!
# The graded label action of the column fibre

Evaluation on a column monomial fibre kills the horizontal ordered
coordinates and transports the vertical coordinates to the ordinary
coinvariant generators. The comparison respects every homogeneous piece and
the action of each label permutation.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open Character MonomialChart.Atlas MvPolynomial

universe u

section Comparison

variable (K : Type u) [Field K] {n : ℕ}
variable {A : Type u} [CommRing A] [Algebra K A]

local notation "Q" => Ideal.Quotient.mkₐ K (coinvariantIdeal K n)
local notation "F" => Coinvariant K n

variable (e : Coinvariant K n ≃ₐ[K] A) (f : OrderedCoordinateRing K n →ₐ[K] A)
variable (he : f = AlgHom.comp (e.toAlgHom : Coinvariant K n →ₐ[K] A)
  (AlgHom.comp (Ideal.Quotient.mkₐ K (coinvariantIdeal K n)) (verticalPolynomialProjection K n)))

include he

theorem gradedFiberComparison_piece_eq (d : ℕ) :
    Submodule.map (e.toLinearMap : F →ₗ[K] A) (coinvariantHomogeneousPiece K n d) =
      orderedQuotientHomogeneousSubmodule f (0, d) := by
  unfold coinvariantHomogeneousPiece gradedQuotientPiece orderedQuotientHomogeneousSubmodule
  rw [he, AlgHom.comp_toLinearMap, AlgHom.comp_toLinearMap, Submodule.map_comp,
    Submodule.map_comp, map_weightedHomogeneousSubmodule_zero_horizontal]
  rfl

/-- The coinvariant degree piece maps isomorphically onto the pure vertical
piece whenever the underlying equivalence identifies the ordered coordinates. -/
def gradedFiberComparison (d : ℕ) :
    coinvariantHomogeneousPiece K n d ≃ₗ[K] orderedQuotientHomogeneousSubmodule f (0, d) :=
  (Submodule.equivMapOfInjective (e.toLinearMap : F →ₗ[K] A) e.injective _).trans
    (LinearEquiv.ofEq _ _ (gradedFiberComparison_piece_eq K e f he d))

theorem gradedFiberComparison_eq_bot_of_horizontal_pos (h d : ℕ) (hh : 0 < h) :
    orderedQuotientHomogeneousSubmodule f (h, d) = ⊥ := by
  unfold orderedQuotientHomogeneousSubmodule
  rw [he, AlgHom.comp_toLinearMap, AlgHom.comp_toLinearMap, Submodule.map_comp,
    Submodule.map_comp, map_weightedHomogeneousSubmodule_pos_horizontal K n h d hh,
    Submodule.map_bot, Submodule.map_bot]

variable (g : A →ₐ[K] A) (σ : Equiv.Perm (OrderedLabel.{u} n))

local notation "σ₀" => Equiv.permCongr (Equiv.ulift : OrderedLabel n ≃ Fin n) σ

/-- Label permutations transport, on coordinates, to the permutation of the
ordinary coinvariant generators. -/
theorem gradedFiberComparison_relabel (hg : ∀ p : OrderedCoordinateRing K n,
    g (f p) = f (rename (fun v : OrderedLabel.{u} n × Bool ↦ (σ v.1, v.2)) p)) :
    g.comp e.toAlgHom = e.toAlgHom.comp
      (gradedQuotientAction (rename σ₀) (coinvariantIdeal K n) (coinvariantIdeal_mapsTo_rename K n σ₀)) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  have h := hg (X ((Equiv.ulift : OrderedLabel.{u} n ≃ Fin n).symm i, true))
  rw [rename_X, he] at h
  simp only [AlgHom.comp_apply, verticalPolynomialProjection_X_true] at h
  change g (e (Q (X i))) = e (Q (rename σ₀ (X i)))
  rw [rename_X]
  exact h

/-- The corresponding restricted linear endomorphisms have the same trace. -/
theorem gradedFiberComparison_trace (hg : ∀ p : OrderedCoordinateRing K n,
    g (f p) = f (rename (fun v : OrderedLabel.{u} n × Bool ↦ (σ v.1, v.2)) p))
    (d : ℕ) (hStable : ∀ p ∈ orderedQuotientHomogeneousSubmodule f (0, d),
      g p ∈ orderedQuotientHomogeneousSubmodule f (0, d)) :
    LinearMap.trace K _ (g.toLinearMap.restrict hStable) =
      LinearMap.trace K _ (coinvariantHomogeneousRename K n σ₀ d) := by
  let E := gradedFiberComparison K e f he d
  let b : Module.End K (orderedQuotientHomogeneousSubmodule f (0, d)) :=
    g.toLinearMap.restrict hStable
  have hConj : E.conj (coinvariantHomogeneousRename K n σ₀ d) = b := by
    apply LinearMap.ext
    intro x
    let y := E.symm x
    have h := (DFunLike.congr_fun (gradedFiberComparison_relabel K e f he g σ hg) (y : F)).symm
    apply Subtype.ext
    change (E (coinvariantHomogeneousRename K n σ₀ d y) : A) = g (x : A)
    have hx : e (y : F) = (x : A) := congrArg Subtype.val (E.apply_symm_apply x)
    exact h.trans (congrArg g hx)
  change LinearMap.trace K _ b = _
  rw [← hConj, LinearMap.trace_conj']

end Comparison

end QtSelection.Geometry.Column
