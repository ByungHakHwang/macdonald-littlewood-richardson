import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AffinePair
import QtSelection.Geometry.MonomialChart.Atlas.PlaneDegeneration
import QtSelection.Geometry.MonomialChart.PlaneParameterOpen

/-!
# Simultaneous weighted specialization of nested Hilbert points

The two weighted standard-basis families use the same admissible coordinate
weights. Their containment ideal vanishes because all its polynomials
vanish at every nonzero parameter.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable
open QuadraticChart (PlaneVar)

universe u

variable {K : Type u} [Field K] [Infinite K] {n m : ℕ}

private theorem ideal_le_of_unit_specializations
    (F : AffineFamily PlaneVar (Polynomial K) n) (G : AffineFamily PlaneVar (Polynomial K) m)
    (h : ∀ u : Kˣ, (G.baseChange (Polynomial.evalRingHom (u : K))).ideal ≤
      (F.baseChange (Polynomial.evalRingHom (u : K))).ideal) :
    G.ideal ≤ F.ideal := by
  have hI : F.containmentIdeal G ≤ ⊥ := by
    intro p hp
    apply Ideal.mem_bot.mpr
    by_contra hne
    have hprod := mul_ne_zero Polynomial.X_ne_zero hne
    obtain ⟨t, ht⟩ := (Polynomial.eventually_eval_ne_zero_cofinite hprod).exists
    rw [Polynomial.eval_mul, Polynomial.eval_X] at ht
    let u := Units.mk0 t (left_ne_zero_of_mul ht)
    have hz : p.eval t = 0 := RingHom.mem_ker.mp
      ((AffineFamily.containmentIdeal_le_ker_iff F G (Polynomial.evalRingHom (u : K))).mpr (h u) hp)
    exact (right_ne_zero_of_mul ht) hz
  have hker : F.containmentIdeal G ≤ RingHom.ker (RingHom.id (Polynomial K)) := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id]
    exact hI
  simpa only [AffineFamily.baseChange_id] using
    (AffineFamily.containmentIdeal_le_ker_iff F G (RingHom.id (Polynomial K))).mp hker

/-- A nested pair has a simultaneous weighted degeneration. At zero both
quotients are the standard monomial quotients. At every unit parameter the
two ideals are rescaled by the same automorphism. -/
theorem exists_nestedFamilies_weightedSpecialization (hn : 0 < n) (hm : 0 < m)
    (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (h : G.ideal ≤ F.ideal) :
    ∃ (d : ℕ) (F' : AffineFamily PlaneVar (Polynomial K) n)
      (G' : AffineFamily PlaneVar (Polynomial K) m),
      0 < d ∧ G'.ideal ≤ F'.ideal ∧
      (ferrersDiagram F.ideal).card = n ∧ (ferrersDiagram G.ideal).card = m ∧
      F'.baseChange (Polynomial.evalRingHom 1) = F ∧
      G'.baseChange (Polynomial.evalRingHom 1) = G ∧
      (F'.baseChange (Polynomial.evalRingHom 0)).ideal =
        TraceBridge.renamedDiagramIdeal K (ferrersDiagram F.ideal) ∧
      (G'.baseChange (Polynomial.evalRingHom 0)).ideal =
        TraceBridge.renamedDiagramIdeal K (ferrersDiagram G.ideal) ∧
      ∀ u : Kˣ,
        (F'.baseChange (Polynomial.evalRingHom (u : K))).ideal =
          F.ideal.comap (namedChartPlaneScale (u ^ d) u).toRingHom ∧
        (G'.baseChange (Polynomial.evalRingHom (u : K))).ideal =
          G.ideal.comap (namedChartPlaneScale (u ^ d) u).toRingHom := by
  let N := max ((ferrersDiagram F.ideal).cells.sup Prod.fst)
    ((ferrersDiagram G.ideal).cells.sup Prod.fst)
  have hNF (i : ℕ × ℕ) (hi : i ∈ (ferrersDiagram F.ideal).cells) : i.1 ≤ N :=
    (Finset.le_sup (f := Prod.fst) hi).trans (le_max_left _ _)
  have hNG (i : ℕ × ℕ) (hi : i ∈ (ferrersDiagram G.ideal).cells) : i.1 ≤ N :=
    (Finset.le_sup (f := Prod.fst) hi).trans (le_max_right _ _)
  obtain ⟨F', hCardF, hOneF, hZeroF, hOrbitF⟩ :=
    exists_planeFamily_weightedSpecialization_of_bound hn F N hNF
  obtain ⟨G', hCardG, hOneG, hZeroG, hOrbitG⟩ :=
    exists_planeFamily_weightedSpecialization_of_bound hm G N hNG
  have h' : G'.ideal ≤ F'.ideal := ideal_le_of_unit_specializations F' G' fun u ↦ by
    rw [hOrbitF u, hOrbitG u]
    exact Ideal.comap_mono h
  exact ⟨N + 1, F', G', Nat.zero_lt_succ N, h', hCardF, hCardG,
    hOneF, hOneG, hZeroF, hZeroG, fun u ↦ ⟨hOrbitF u, hOrbitG u⟩⟩

private abbrev fieldPrime : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩

omit [Infinite K] in
/-- Evaluating the parameter line agrees with taking the two nested families'
base changes. -/
theorem nestedHilbertClassifying_at_polynomialEvalPrime
    (F : AffineFamily PlaneVar (Polynomial K) n) (G : AffineFamily PlaneVar (Polynomial K) m)
    (h : G.ideal ≤ F.ideal) (t : K) :
    nestedHilbertClassifying (S := K) F G h (polynomialEvalPrime t) =
      nestedHilbertClassifying (S := K) (F.baseChange (Polynomial.evalRingHom t))
        (G.baseChange (Polynomial.evalRingHom t)) (Ideal.map_mono h) (fieldPrime (K := K)) := by
  have hBC := nestedHilbertClassifying_baseChange (S := K) F G h (Polynomial.aeval t)
  exact congrArg (fun f : Spec (CommRingCat.of K) ⟶ nestedHilbertScheme K n m ↦
    f (fieldPrime (K := K))) hBC

end QtSelection.Geometry.MonomialChart.Atlas
