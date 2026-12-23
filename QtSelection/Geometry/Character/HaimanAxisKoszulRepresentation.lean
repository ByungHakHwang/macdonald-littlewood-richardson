import QtSelection.Geometry.Character.HaimanAxisKoszulTermComposition
import QtSelection.Geometry.Character.LinearChainActionComposition

/-!
# The label and torus actions on actual coordinate Koszul homology

The product-group action on the one-axis complex induces a representation
on its homology. Its weighted action is the product of the pure torus and
pure label maps on that same homology group.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev homologyLabels (μ : YoungDiagram) := OrderedLabel.{0} μ.card
private abbrev actionGroup (K : Type) [Field K] (μ : YoungDiagram) :=
  (Kˣ × Kˣ) × Equiv.Perm (homologyLabels μ)

local notation "Labels" => homologyLabels μ
local notation "C" => monomialAxisKoszulComplex K μ

/-- The combined torus and label action on the actual coordinate complex. -/
def monomialAxisKoszulActionMonoidHom (hμ : 0 < μ.card) (axis : Bool) :
    actionGroup K μ →* (C axis).Action where
  toFun g := monomialAxisKoszulAction K μ hμ g.1.1 g.1.2 axis g.2
  map_one' := by
    apply LinearChain.Action.ext_term
    intro r
    exact monomialAxisKoszulTermMap_one K μ hμ axis r
  map_mul' := by
    rintro ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
    apply LinearChain.Action.ext_term
    intro r
    exact monomialAxisKoszulTermMap_mul K μ hμ axis r a b c d σ τ

/-- The resulting product-group action on homology. -/
def monomialAxisKoszulHomologyAction (hμ : 0 < μ.card) (axis : Bool) (r : ℕ) :
    Representation K (actionGroup K μ) ((C axis).homology r) :=
  (LinearChain.Action.onHomologyMonoidHom (C axis) r).comp
    (monomialAxisKoszulActionMonoidHom K μ hμ axis)

/-- The ordinary label representation on one homology group. -/
def monomialAxisKoszulHomologyLabelRepresentation (hμ : 0 < μ.card) (axis : Bool) (r : ℕ) :
    Representation K (Equiv.Perm Labels) ((C axis).homology r) :=
  (monomialAxisKoszulHomologyAction K μ hμ axis r).comp (MonoidHom.inr _ _)

/-- Pure torus scaling on one homology group. -/
def monomialAxisKoszulHomologyTorusMap (hμ : 0 < μ.card) (axis : Bool) (r : ℕ) (a b : Kˣ) :
    Module.End K ((C axis).homology r) :=
  monomialAxisKoszulHomologyAction K μ hμ axis r ((a, b), 1)

theorem monomialAxisKoszulHomologyTorusMap_commute_label (hμ : 0 < μ.card)
    (axis : Bool) (r : ℕ) (a b : Kˣ) (σ : Equiv.Perm Labels) :
    Commute (monomialAxisKoszulHomologyTorusMap K μ hμ axis r a b)
      (monomialAxisKoszulHomologyLabelRepresentation K μ hμ axis r σ) := by
  change Commute (monomialAxisKoszulHomologyAction K μ hμ axis r ((a, b), 1))
    (monomialAxisKoszulHomologyAction K μ hμ axis r (1, σ))
  have h : Commute (((a, b), 1) : actionGroup K μ) (1, σ) := by
    change ((a, b) * 1, (1 : Equiv.Perm Labels) * σ) = (1 * (a, b), σ * 1)
    rw [mul_one, one_mul, one_mul, mul_one]
  exact h.map (monomialAxisKoszulHomologyAction K μ hμ axis r)

theorem monomialAxisKoszulAction_onHomology_eq_torus_mul_label (hμ : 0 < μ.card)
    (axis : Bool) (r : ℕ) (a b : Kˣ) (σ : Equiv.Perm Labels) :
    (monomialAxisKoszulAction K μ hμ a b axis σ).onHomology r =
      monomialAxisKoszulHomologyTorusMap K μ hμ axis r a b *
        monomialAxisKoszulHomologyLabelRepresentation K μ hμ axis r σ := by
  let ρ := monomialAxisKoszulHomologyAction K μ hμ axis r
  change ρ ((a, b), σ) = ρ ((a, b), 1) * ρ (1, σ)
  rw [← ρ.map_mul]
  congr 1
  change ((a, b), σ) = ((a, b) * 1, (1 : Equiv.Perm Labels) * σ)
  rw [mul_one, one_mul]

private theorem finite_linearChain_homology {V : ℕ → Type}
    [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)] (complex : LinearChain K V) (r : ℕ)
    [Module.Finite K (V r)] : Module.Finite K (complex.homology r) := by
  let _ : IsNoetherian K (V r) := isNoetherian_of_isNoetherianRing_of_finite K (V r)
  infer_instance

/-- The actual Koszul homology as a finite-dimensional label representation. -/
def monomialAxisKoszulHomologyFDRep (hμ : 0 < μ.card) (axis : Bool) (r : ℕ) :
    FDRep K (Equiv.Perm Labels) := by
  let _ : Module.Finite K (monomialIsospectralFiberRing K μ) :=
    monomialIsospectralFiberRing_finite K μ hμ
  let _ : Module.Finite K (Koszul.grade K Labels r) :=
    Module.Finite.of_basis (Koszul.gradeBasis K Labels r)
  let _ : Module.Finite K (monomialAxisKoszulTerm K μ r) :=
    Module.Finite.tensorProduct K (monomialIsospectralFiberRing K μ) (Koszul.grade K Labels r)
  let _ : Module.Finite K ((C axis).homology r) :=
    finite_linearChain_homology K (C axis) r
  exact FDRep.of (monomialAxisKoszulHomologyLabelRepresentation K μ hμ axis r)

end QtSelection.Geometry.Character
