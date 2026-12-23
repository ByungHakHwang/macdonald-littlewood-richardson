import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph
import QtSelection.Geometry.MonomialChart.Representable.OrbitNaturality

/-!
# The nested Hilbert incidence on a pair of Ferrers charts

A pair belongs to the incidence precisely when every multiplication relation
of the second family vanishes in the quotient algebra of the first family.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial
open QuadraticChart (Plane PlaneVar)

universe u

section Algebra

variable {A R ι κ : Type u} [CommRing A] [CommRing R]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {d : ι → ℕ × ℕ} {e : κ → ℕ × ℕ}

private def relationOrbitIdeal (F : MatrixPoint A d) (G : MatrixPoint A e) : Ideal A :=
  Ideal.span (Set.range fun p : PlaneVar × κ × ι ↦ F.toOperators.orbit
    (G.toOperators.relation p.1 p.2.1) p.2.2)

private theorem relationOrbitIdeal_fg (F : MatrixPoint A d) (G : MatrixPoint A e) :
    (relationOrbitIdeal F G).FG := by
  exact Submodule.fg_span (Set.finite_range _)

private theorem relationOrbitIdeal_le_ker_iff
    (F : MatrixPoint A d) (G : MatrixPoint A e) {i₀ : ι} {j₀ : κ}
    (hd : d i₀ = (0, 0)) (he : e j₀ = (0, 0)) (f : A →+* R) :
    relationOrbitIdeal F G ≤ RingHom.ker f ↔
      G.toOperators.ideal.map (MvPolynomial.map f) ≤ F.toOperators.ideal.map (MvPolynomial.map f) := by
  rw [← G.toOperators.relationIdeal_eq he, map_ideal_toOperators F f hd, Operators.relationIdeal,
    Ideal.map_span, ← Set.range_comp, Ideal.span_le, relationOrbitIdeal, Ideal.span_le]
  constructor
  · intro h p hp
    obtain ⟨⟨v, j⟩, rfl⟩ := hp
    change MvPolynomial.map f (G.toOperators.relation v j) ∈ (F.map f).toOperators.ideal
    apply ((F.map f).toOperators.mem_ideal_iff_orbit_eq_zero _).mpr
    rw [MatrixPoint.map_orbit]
    funext i
    exact RingHom.mem_ker.mp (h ⟨(v, j, i), rfl⟩)
  · intro hI c hc
    obtain ⟨⟨v, j, i⟩, rfl⟩ := hc
    have hmem : MvPolynomial.map f (G.toOperators.relation v j) ∈ (F.map f).toOperators.ideal :=
      hI ⟨(v, j), rfl⟩
    have hz := ((F.map f).toOperators.mem_ideal_iff_orbit_eq_zero _).mp hmem
    rw [MatrixPoint.map_orbit] at hz
    exact RingHom.mem_ker.mpr (congrFun hz i)

private abbrev quotientBy (I : Ideal A) : Type u := A ⧸ I

private abbrev specOfQuotient (I : Ideal A) : Scheme.{u} :=
  Spec (CommRingCat.of (quotientBy I))

private def specQuotientInclusion (I : Ideal A) :
    specOfQuotient I ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

private theorem specQuotientInclusion_closed (I : Ideal A) :
    IsClosedImmersion (specQuotientInclusion I) := by
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

private theorem existsUnique_specQuotientLift_iff (I : Ideal A) (f : A →+* R) :
    (∃! g : Spec (CommRingCat.of R) ⟶ specOfQuotient I,
      g ≫ specQuotientInclusion I = Spec.map (CommRingCat.ofHom f)) ↔ I ≤ RingHom.ker f := by
  constructor
  · rintro ⟨g, hg, _⟩
    rw [specQuotientInclusion, ← Spec.map_preimage g, ← Spec.map_comp, Spec.map_inj] at hg
    have eq := congrArg CommRingCat.Hom.hom hg
    intro x hx
    apply RingHom.mem_ker.mpr
    have he : (Spec.preimage g).hom (Ideal.Quotient.mk I x) = f x :=
      DFunLike.congr_fun eq x
    rw [← he, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · intro hf
    let q := Ideal.Quotient.lift I f (fun x hx ↦ RingHom.mem_ker.mp (hf hx))
    let g := Spec.map (CommRingCat.ofHom q)
    have hg : g ≫ specQuotientInclusion I = Spec.map (CommRingCat.ofHom f) := by
      dsimp only [g, specQuotientInclusion]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    let _ := specQuotientInclusion_closed I
    exact ⟨g, hg, fun g' hg' ↦ (cancel_mono (specQuotientInclusion I)).mp (hg'.trans hg.symm)⟩

end Algebra

variable (S : Type u) [CommRing S] {n m : ℕ} (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)

local notation "Pair" => PairRing S D E

private def nestedFirstMatrixPoint : MatrixPoint Pair (ferrersWords D) :=
  pointOfHom (Algebra.TensorProduct.includeLeft (R := S))

private def nestedSecondMatrixPoint : MatrixPoint Pair (ferrersWords E) :=
  pointOfHom (Algebra.TensorProduct.includeRight (R := S))

/-- The ideal defining containment of the second universal ideal in the first. -/
def nestedChartIdeal : Ideal Pair :=
  relationOrbitIdeal (nestedFirstMatrixPoint S D E) (nestedSecondMatrixPoint S D E)

/-- The defining equations of the incidence on a chart pair are finite. -/
theorem nestedChartIdeal_fg : (nestedChartIdeal S D E).FG :=
  relationOrbitIdeal_fg _ _

variable {R : Type u} [CommRing R]

/-- A map out of the chart pair kills the incidence ideal exactly when
the pulled-back second ideal is contained in the pulled-back first ideal. -/
theorem nestedChartIdeal_le_ker_iff (hn : 0 < n) (hm : 0 < m) (f : Pair →+* R) :
    nestedChartIdeal S D E ≤ RingHom.ker (R := Pair) (S := R) (F := Pair →+* R) f ↔
      ((secondPairFamily S D E).baseChange f).ideal ≤ ((firstPairFamily S D E).baseChange f).ideal := by
  obtain ⟨_, hD⟩ := ferrersWords_hasOne hn D
  obtain ⟨_, hE⟩ := ferrersWords_hasOne hm E
  simp only [AffineFamily.baseChange_ideal]
  exact relationOrbitIdeal_le_ker_iff (nestedFirstMatrixPoint S D E) (nestedSecondMatrixPoint S D E) hD hE f

/-- The coordinate ring of the nested incidence on a prescribed pair of charts. -/
abbrev nestedChartRing : Type u := quotientBy (A := Pair) (nestedChartIdeal S D E)

instance nestedChartRing_commRing : CommRing (nestedChartRing S D E) :=
  @Ideal.Quotient.commRing Pair inferInstance (nestedChartIdeal S D E)

/-- Algebra maps between commutative rings. The semiring instances always come from the ring
instances, so a map over a field or into a localization has the same type as a general one. -/
abbrev CommRingAlgHom (S A B : Type*) [CommRing S] [CommRing A] [CommRing B] [Algebra S A]
    [Algebra S B] := A →ₐ[S] B

-- These two instances never apply to `nestedChartRing`, and their unification is slow.
-- The low priority puts them after `nestedChartRing_commRing`.
attribute [instance 50] Ideal.Quotient.semiring Ideal.Quotient.commSemiring

/-- Inclusion of the incidence into the affine product of the two charts. -/
def nestedChartInclusion :
    Spec (CommRingCat.of (nestedChartRing S D E)) ⟶ Spec (CommRingCat.of Pair) :=
  @specQuotientInclusion Pair inferInstance (nestedChartIdeal S D E)

instance nestedChartInclusion_isClosedImmersion : IsClosedImmersion (nestedChartInclusion S D E) :=
  @specQuotientInclusion_closed Pair inferInstance (nestedChartIdeal S D E)

/-- The affine incidence has the expected unique factorization property over arbitrary rings. -/
theorem nestedChart_existsUnique_lift_iff (hn : 0 < n) (hm : 0 < m) (f : Pair →+* R) :
    (∃! g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (nestedChartRing S D E)),
      g ≫ nestedChartInclusion S D E = Spec.map (CommRingCat.ofHom (R := Pair) (S := R) f)) ↔
      ((secondPairFamily S D E).baseChange f).ideal ≤ ((firstPairFamily S D E).baseChange f).ideal := by
  let h := @existsUnique_specQuotientLift_iff Pair R inferInstance inferInstance (nestedChartIdeal S D E) f
  let h' := nestedChartIdeal_le_ker_iff S D E hn hm f
  exact h.trans h'

end QtSelection.Geometry.MonomialChart.Atlas
