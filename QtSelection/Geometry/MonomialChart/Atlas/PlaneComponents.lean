import QtSelection.Geometry.GraphOpenClosure.ComponentSpecialization
import QtSelection.Geometry.MonomialChart.Atlas.HilbertProperties
import QtSelection.Geometry.MonomialChart.Atlas.PlaneOpenSpecialization
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Components of the plane Hilbert scheme
-/

open AlgebraicGeometry CategoryTheory Set

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable GraphOpenClosure
open QuadraticChart (PlaneVar)

variable {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}

/-- Every closed point over an algebraically closed coefficient field is
represented by an affine plane quotient over the same field. -/
theorem exists_familyToFerrers_eq_closedPoint (hn : 0 < n) (x : ferrersScheme K hn)
    (hx : IsClosed {x}) :
    ∃ F : AffineFamily PlaneVar K n,
      familyToFerrers (S := K) hn F (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) = x := by
  let π := ferrersToBase K hn
  let p := pointOfClosedPoint π x hx
  have hp : p ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    simp [p, Algebra.algebraMap_self]
  obtain ⟨F, hF⟩ := exists_familyToFerrers_eq hn p hp
  exact ⟨F, by rw [hF]; exact pointOfClosedPoint_apply π x hx _⟩

/-- Field-valued plane quotient families give a dense set of Hilbert points. -/
theorem dense_range_familyToFerrers_field (hn : 0 < n) :
    Dense (Set.range fun F : AffineFamily PlaneVar K n ↦
      familyToFerrers (S := K) hn F (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)) := by
  let : JacobsonSpace (ferrersScheme K hn) := LocallyOfFiniteType.jacobsonSpace (ferrersToBase K hn)
  have hd : Dense (closedPoints (ferrersScheme K hn)) :=
    dense_iff_closure_eq.mpr closure_closedPoints
  exact hd.mono fun x hx ↦ exists_familyToFerrers_eq_closedPoint hn x hx

/-- If all the monomial points lie in just one common component, weighted
specialization forces the entire positive-length Hilbert scheme to be
irreducible. -/
theorem isIrreducibleSpace_ferrers_of_monomialComponents (hn : 0 < n)
    (C₀ : Set (ferrersScheme K hn)) (hC₀ : C₀ ∈ irreducibleComponents (ferrersScheme K hn))
    (hMonomial : ∀ (D : YoungDiagram) (_ : D.card = n) (F : AffineFamily PlaneVar K n),
      F.ideal = TraceBridge.renamedDiagramIdeal K D →
      ∀ C ∈ irreducibleComponents (ferrersScheme K hn),
        familyToFerrers (S := K) hn F (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) ∈ C → C = C₀) :
    IrreducibleSpace (ferrersScheme K hn) := by
  let : IsNoetherian (ferrersScheme K hn) := by
    cases n with
    | zero => exact (Nat.not_lt_zero _ hn).elim
    | succ n => exact hilbertScheme_isNoetherian K (n + 1)
  let P : Set (ferrersScheme K hn) := {x | ∃ (D : YoungDiagram) (_ : D.card = n)
    (F : AffineFamily PlaneVar K n), F.ideal = TraceBridge.renamedDiagramIdeal K D ∧
    familyToFerrers (S := K) hn F (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) = x}
  refine (irreducibleSpace_def _).mpr (isIrreducible_univ_of_families
    (dense_range_familyToFerrers_field hn) hC₀ (P := P) ?_ ?_)
  · rintro p ⟨D, hD, F, hI, rfl⟩
    exact hMonomial D hD F hI
  · rintro x ⟨F, rfl⟩
    obtain ⟨D, G, hD, hOne, hZero⟩ := exists_planeFamily_monomialSpecialization hn F
    let f := familyToFerrers (S := K) hn G
    let p := f (polynomialEvalPrime 0)
    have hRange : IsIrreducible (Set.range f) := by
      have h := (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum (Polynomial K))).image
        f f.continuous.continuousOn
      change IsIrreducible ((fun p : PrimeSpectrum (Polynomial K) ↦ f p) '' Set.univ) at h
      rwa [Set.image_univ] at h
    refine ⟨p, ⟨D, hD, G.baseChange (Polynomial.evalRingHom 0), hZero,
      familyToFerrers_at_polynomialEvalPrime hn G 0⟩, Set.range f, hRange, ?_, ⟨_, rfl⟩⟩
    exact ⟨polynomialEvalPrime 1, (familyToFerrers_at_polynomialEvalPrime hn G 1).symm.trans
      (congrArg (fun H : AffineFamily PlaneVar K n ↦ familyToFerrers (S := K) hn H
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)) hOne)⟩

end QtSelection.Geometry.MonomialChart.Atlas
