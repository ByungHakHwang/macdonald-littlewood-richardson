import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.CycleMultiplication
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Finiteness of the map from ordered points to cycle coefficients

Setting one pencil coordinate to zero and the other to one gives a monic
polynomial for the corresponding coordinate of every labelled point. Those
polynomials lift from the coefficient space, so its ordered points are finite
over it. This also makes the ordered coefficient fibre product finite over
the Ferrers scheme.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

private def specializePencil (R : Type u) [CommRing R] (b : Bool) :
    MvPolynomial Bool R →+* R :=
  MvPolynomial.eval (fun c ↦ if c = b then 1 else 0)

private theorem specializePencil_comp_map {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (b : Bool) :
    (specializePencil T b).comp (MvPolynomial.map f) = f.comp (specializePencil R b) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [specializePencil]
  · intro c
    by_cases h : c = b <;> simp [specializePencil, h]

variable (S : Type u) [CommRing S] (n : ℕ)

private abbrev CoeffRing := MvPolynomial (CycleIndex.{u} n) S

/-- The specialization of the universal coefficient form along a coordinate axis. -/
private def coordinatePolynomial (b : Bool) : Polynomial (CoeffRing S n) :=
  (cycleFormOfCoefficients (fun p : CycleIndex.{u} n ↦ MvPolynomial.X p)).map
    (specializePencil (CoeffRing S n) b)

private theorem coordinatePolynomial_map (b : Bool) :
    (coordinatePolynomial S n b).map (orderedCycleCoefficientHom S n).toRingHom =
      ∏ i : OrderedLabel.{u} n, (Polynomial.X - Polynomial.C
        (MvPolynomial.X (i, b) : OrderedCoordinateRing S n)) := by
  let f := orderedCycleCoefficientHom S n
  unfold coordinatePolynomial
  rw [Polynomial.map_map, ← specializePencil_comp_map, ← Polynomial.map_map,
    cycleFormOfCoefficients_map]
  change (cycleFormOfCoefficients (fun p : CycleIndex.{u} n ↦ f (MvPolynomial.X p))).map _ = _
  simp only [f, orderedCycleCoefficientHom, MvPolynomial.aeval_X, orderedPointForm_eq_diagonal]
  rw [cycleFormOfCoefficients_form _ _ (by simp), CycleForm.form_diagonal]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  apply Finset.prod_congr rfl
  intro i _
  cases b <;> simp [specializePencil, universalOrderedPoint]

/-- The coefficient map to the coordinate ring of ordered points is finite. -/
theorem orderedCycleCoefficientHom_finite : (orderedCycleCoefficientHom S n).toRingHom.Finite := by
  let A := CoeffRing S n
  let B := OrderedCoordinateRing S n
  let f : A →ₐ[S] B := orderedCycleCoefficientHom S n
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let _ : IsScalarTower S A B := IsScalarTower.of_algebraMap_eq (fun s ↦ (f.commutes s).symm)
  have hX (i : OrderedLabel.{u} n × Bool) : IsIntegral A (MvPolynomial.X i : B) := by
    let p : Polynomial B :=
      ∏ j : OrderedLabel.{u} n, (Polynomial.X - Polynomial.C (MvPolynomial.X (j, i.2) : B))
    have hp : p.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)
    have hpLift : p ∈ Polynomial.lifts f.toRingHom :=
      (Polynomial.mem_lifts p).mpr ⟨coordinatePolynomial S n i.2, coordinatePolynomial_map S n i.2⟩
    obtain ⟨q, hq, _, hMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hpLift hp
    refine ⟨q, hMonic, ?_⟩
    change Polynomial.eval₂ f.toRingHom (MvPolynomial.X i) q = 0
    rw [Polynomial.eval₂_eq_eval_map, hq]
    unfold p
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i.1)
    simp
  have hIntegral : (⊤ : Subalgebra S B) ≤ (integralClosure A B).restrictScalars S := by
    rw [← MvPolynomial.adjoin_range_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact hX i
  let _ : Algebra.IsIntegral A B := ⟨fun x ↦ hIntegral (show x ∈ (⊤ : Subalgebra S B) from trivial)⟩
  let _ : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType S A B
  exact Algebra.IsIntegral.finite

/-- The morphism from ordered points to the cycle coefficient scheme is finite. -/
instance orderedCycleMap_isFinite : IsFinite (orderedCycleMap S n) := by
  unfold orderedCycleMap
  exact (IsFinite.SpecMap_iff _).mpr (orderedCycleCoefficientHom_finite S n)

/-- In the ordered coefficient fibre product, projection to the Ferrers scheme is finite. -/
instance orderedCoefficientFiberProduct_isFinite {k : ℕ} (hk : 0 < k) :
    IsFinite (pullback.fst (ferrersCycleMap S hk) (orderedCycleMap S k)) := by
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
