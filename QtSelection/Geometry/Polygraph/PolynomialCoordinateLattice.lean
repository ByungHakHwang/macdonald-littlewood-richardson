import QtSelection.Geometry.Polygraph.BasisSpanLattice
import QtSelection.Geometry.Polygraph.OrderedHorizontalCuts
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Radical sums of intersections of horizontal coordinate ideals
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R σ : Type*) [CommRing R]

local notation "P" => MvPolynomial σ R

private def coordinateIdeal (s : Set σ) : Ideal P := Ideal.span (MvPolynomial.X '' s)

private def coordinateSupport (s : Set σ) : Set (σ →₀ ℕ) :=
  {e | ∃ i ∈ s, e i ≠ 0}

private theorem coordinateIdeal_eq_basisSubsetSpan (s : Set σ) :
    (coordinateIdeal R σ s).restrictScalars R =
      basisSubsetSpan (MvPolynomial.basisMonomials σ R) (coordinateSupport σ s) := by
  ext p
  change p ∈ Ideal.span (MvPolynomial.X '' s : Set P) ↔
    p ∈ basisSubsetSpan (MvPolynomial.basisMonomials σ R) (coordinateSupport σ s)
  rw [MvPolynomial.mem_ideal_span_X_image, basisSubsetSpan, Module.Basis.mem_span_image]
  rfl

private theorem coordinateIdeal_sup (s t : Set σ) :
    coordinateIdeal R σ s ⊔ coordinateIdeal R σ t = coordinateIdeal R σ (s ∪ t) := by
  simp only [coordinateIdeal, Set.image_union, Ideal.span_union]

private theorem restrictScalars_ideal_iInf {η : Type*} (I : η → Ideal P) :
    (⨅ i, I i).restrictScalars R = ⨅ i, (I i).restrictScalars R := by
  ext p
  change p ∈ (⨅ i, I i : Ideal P) ↔ p ∈ (⨅ i, (I i).restrictScalars R : Submodule R P)
  simp only [Ideal.mem_iInf, Submodule.mem_iInf, Submodule.restrictScalars_mem]

/-- The sum of two intersections of polynomial coordinate ideals is the
intersection of the pairwise coordinate sums. -/
theorem polynomialCoordinateIdeal_iInf_sup_iInf {γ δ : Type*}
    (s : γ → Set σ) (t : δ → Set σ) :
    (⨅ j, Ideal.span (MvPolynomial.X '' s j : Set P)) ⊔
        (⨅ k, Ideal.span (MvPolynomial.X '' t k : Set P)) =
      ⨅ p : γ × δ, Ideal.span (MvPolynomial.X '' (s p.1 ∪ t p.2) : Set P) := by
  change (⨅ j, coordinateIdeal R σ (s j)) ⊔ (⨅ k, coordinateIdeal R σ (t k)) =
    ⨅ p : γ × δ, coordinateIdeal R σ (s p.1 ∪ t p.2)
  have h (I J : Ideal P) : (I ⊔ J).restrictScalars R =
      I.restrictScalars R ⊔ J.restrictScalars R :=
    Submodule.restrictScalars_sup R _ _
  apply Submodule.restrictScalars_injective R
  rw [← funext (fun p : γ × δ ↦ coordinateIdeal_sup R σ (s p.1) (t p.2)),
    h]
  simp only [restrictScalars_ideal_iInf, h, coordinateIdeal_eq_basisSubsetSpan]
  exact basisSubsetSpan_iInf_sup_iInf (MvPolynomial.basisMonomials σ R)
    (coordinateSupport σ ∘ s) (coordinateSupport σ ∘ t)

variable (ι : Type*) [DecidableEq ι]

/-- The same distributive identity for the original horizontal coordinates. -/
theorem orderedHorizontalIdeal_iInf_sup_iInf {γ δ : Type*}
    (s : γ → Finset ι) (t : δ → Finset ι) :
    (⨅ j, orderedHorizontalIdeal R ι (s j)) ⊔ (⨅ k, orderedHorizontalIdeal R ι (t k)) =
      ⨅ p : γ × δ, orderedHorizontalIdeal R ι (s p.1 ∪ t p.2) := by
  simpa only [orderedHorizontalIdeal, Finset.coe_union, Set.image_union,
    Set.image_image, Function.comp_def] using
    polynomialCoordinateIdeal_iInf_sup_iInf R (ι × Bool)
      (fun j ↦ (fun i : ι ↦ (i, false)) '' (s j : Set ι))
      (fun k ↦ (fun i : ι ↦ (i, false)) '' (t k : Set ι))

end QtSelection.Geometry.Polygraph
