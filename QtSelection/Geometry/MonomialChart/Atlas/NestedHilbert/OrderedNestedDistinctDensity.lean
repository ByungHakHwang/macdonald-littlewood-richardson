import QtSelection.Geometry.GraphOpenClosure.StalkComponents
import QtSelection.Geometry.MonomialChart.Atlas.MonomialDistinctClosure
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Degeneration
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Distraction
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedResidualCycle
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Smooth
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Quotient
import QtSelection.Geometry.SmoothStalkOverField
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Density of distinct shorter families in the consecutive incidence

A nested pair and its monomial specialization belong to a common irreducible
component. The monomial point has a domain stalk and a simultaneous Newton
smoothing, so the component also contains a flag with distinct shorter support.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open CycleForm (planeFamilyForm)
open Distraction GraphOpenClosure Representable Replication

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K]

local instance : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective

local instance : Infinite K := Infinite.of_injective (fun i : ℕ ↦ (i : K)) Nat.cast_injective

private abbrev fieldPoint : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩

private def hilbertDistinctOpen : (n : ℕ) → (hilbertScheme K n).Opens
  | 0 => ⊤
  | n + 1 => ⟨distinctHilbertImage K (Nat.succ_pos n), distinctHilbertImage_isOpen (Nat.succ_pos n) K⟩

/-- The open of ordinary nested flags with a distinct shorter support. -/
def nestedHilbertFirstDistinctOpen (n m : ℕ) : (nestedHilbertScheme K n m).Opens :=
  (nestedHilbertFirstProjection K n m) ⁻¹ᵁ hilbertDistinctOpen K n

private theorem polynomialClassifying_mem_hilbertDistinctOpen {n : ℕ}
    (F : AffineFamily PlaneVar (Polynomial K) n) (t : K)
    (p : OrderedLabel.{u} n → K × K) (hp : Function.Injective p)
    (hForm : planeFamilyForm (F.baseChange (Polynomial.evalRingHom t)) = orderedPointForm p) :
    (((hilbertFamilyNaturalIso K n).hom.app (CommAlgCat.of K (Polynomial K))) F).val
      (polynomialEvalPrime t) ∈ hilbertDistinctOpen K n := by
  cases n with
  | zero => trivial
  | succ n =>
    change familyToFerrers (S := K) (Nat.succ_pos n) F (polynomialEvalPrime t) ∈ distinctHilbertImage K _
    rw [← familyToFerrers_at_polynomialEvalPrime]
    exact familyToFerrers_mem_distinctHilbertImage_of_orderedForm K _ _ p hp hForm

omit [Algebra ℚ K] in
private theorem diagram_le_of_renamedIdeal_le {D E : YoungDiagram}
    (h : TraceBridge.renamedDiagramIdeal K E ≤ TraceBridge.renamedDiagramIdeal K D) : D ≤ E := by
  intro c hc
  by_contra hnot
  let e := MonomialTangent.cellExponent c
  have he : (e 1, e 0) = c := by simp [e]
  let p := MvPolynomial.monomial e (1 : K)
  have hp : p ∈ MonomialTangent.diagramIdeal K E := by
    apply (MonomialTangent.mem_diagramIdeal_iff K E p).mpr
    intro d hd
    have hne : e ≠ d := fun hEq ↦ hnot (he ▸ hEq.symm ▸ hd)
    simp [p, MvPolynomial.coeff_monomial, hne]
  have hmap : TraceBridge.diagramPlaneEquiv K p ∈ TraceBridge.renamedDiagramIdeal K E :=
    Ideal.mem_map_of_mem _ hp
  obtain ⟨q, hq, heq⟩ := (Ideal.mem_map_iff_of_surjective (TraceBridge.diagramPlaneEquiv K).toRingHom
    (TraceBridge.diagramPlaneEquiv K).surjective).mp (h hmap)
  have hD : p ∈ MonomialTangent.diagramIdeal K D := (TraceBridge.diagramPlaneEquiv K).injective heq ▸ hq
  have hzero := (MonomialTangent.mem_diagramIdeal_iff K D p).mp hD e (he.symm ▸ hc)
  simp [p] at hzero

private theorem monomialFlag_exists_irreducibleSet_meets_distinct {n m : ℕ}
    (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (h : G.ideal ≤ F.ideal)
    (D E : YoungDiagram) (hD : D.card = n) (hE : E.card = m)
    (hF : F.ideal = TraceBridge.renamedDiagramIdeal K D)
    (hG : G.ideal = TraceBridge.renamedDiagramIdeal K E) :
    ∃ C : Set (nestedHilbertScheme K n m), IsIrreducible C ∧
      nestedHilbertClassifying (S := K) F G h (fieldPoint K) ∈ C ∧
      (C ∩ (nestedHilbertFirstDistinctOpen K n m : Set (nestedHilbertScheme K n m))).Nonempty := by
  have hDE : D ≤ E := diagram_le_of_renamedIdeal_le K (hG ▸ hF ▸ h)
  subst n
  subst m
  have hFD : F = namedDiagramAffineFamily K D :=
    AffineFamily.ext (hF.trans (namedDiagramAffineFamily_ideal_eq_renamedDiagramIdeal K D).symm)
  have hGE : G = namedDiagramAffineFamily K E :=
    AffineFamily.ext (hG.trans (namedDiagramAffineFamily_ideal_eq_renamedDiagramIdeal K E).symm)
  subst F
  subst G
  let g := namedStandardNestedSmoothing K D E hDE
  refine ⟨Set.range g, ?_, ?_, ⟨g (polynomialEvalPrime 1), ⟨_, rfl⟩, ?_⟩⟩
  · rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ g.continuous.continuousOn
  · refine ⟨polynomialEvalPrime 0, ?_⟩
    have he := congrArg (fun f : Spec (CommRingCat.of K) ⟶ nestedHilbertScheme K D.card E.card ↦
      f (fieldPoint K)) (namedStandardNestedSmoothing_zero K D E hDE)
    exact he
  · have he : g ≫ nestedHilbertFirstProjection K D.card E.card =
        (((hilbertFamilyNaturalIso K D.card).hom.app (CommAlgCat.of K (Polynomial K)))
          (namedStandardSmoothingFamily K D)).val :=
      (Category.assoc _ _ _).trans (nestedHilbertClassifying_fst (S := K) _ _ _)
    change (nestedHilbertFirstProjection K D.card E.card) (g (polynomialEvalPrime 1)) ∈
      hilbertDistinctOpen K D.card
    rw [← Scheme.Hom.comp_apply, he]
    exact polynomialClassifying_mem_hilbertDistinctOpen K _ 1 (standardSmoothingGridPoints K D 1)
      (standardSmoothingGridPoints_injective K D one_ne_zero)
      (planeFamilyForm_namedStandardSmoothingFamily_fiber K D one_ne_zero)

omit [Algebra ℚ K] in
private theorem nestedHilbertClassifying_congr {n m : ℕ} {R : Type u} [CommRing R] [Algebra K R]
    {F F' : AffineFamily PlaneVar R n} {G G' : AffineFamily PlaneVar R m}
    (h : G.ideal ≤ F.ideal) (h' : G'.ideal ≤ F'.ideal) (hF : F = F') (hG : G = G') :
    nestedHilbertClassifying (S := K) F G h = nestedHilbertClassifying (S := K) F' G' h' := by
  subst F'
  subst G'
  rfl

variable [IsAlgClosed K] (k : ℕ)

local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "π" => nestedHilbertToBase K (k + 1) ((k + 1) + 1)
local notation "U" => nestedHilbertFirstDistinctOpen K (k + 1) ((k + 1) + 1)

/-- The preimage of the shorter distinct support locus is dense in the
ordinary consecutive nested Hilbert scheme. -/
theorem nestedHilbertFirstDistinctOpen_dense : Dense (U : Set N) := by
  let : JacobsonSpace N := LocallyOfFiniteType.jacobsonSpace π
  have hClosed : Dense (closedPoints N) := dense_iff_closure_eq.mpr closure_closedPoints
  apply Dense.of_closure
  apply hClosed.mono
  intro x hx
  let a := pointOfClosedPoint π x hx
  let f := a ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
  let F := nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) f
  let G := nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) f
  have hFG : G.ideal ≤ F.ideal := nestedHilbert_affinePoint_containment K (k + 1) a
  have hClass : nestedHilbertClassifying (S := K) F G hFG = a := by
    apply nestedHilbert_affinePoint_ext
    · rw [nestedHilbertClassifying_overBase]
      simp [a, Algebra.algebraMap_self]
    · exact nestedHilbertClassifying_firstFamily F G hFG
    · exact nestedHilbertClassifying_secondFamily F G hFG
  obtain ⟨d, F', G', hd, hFG', hD, hE, hFone, hGone, hFzero, hGzero, hUnits⟩ :=
    exists_nestedFamilies_weightedSpecialization (Nat.succ_pos k) (Nat.succ_pos (k + 1)) F G hFG
  let b := nestedHilbertClassifying (S := K) F' G' hFG'
  let m := b (polynomialEvalPrime 0)
  have hm (t : K) : b (polynomialEvalPrime t) =
      nestedHilbertClassifying (S := K) (F'.baseChange (Polynomial.evalRingHom t))
        (G'.baseChange (Polynomial.evalRingHom t)) (Ideal.map_mono hFG') (fieldPoint K) :=
    nestedHilbertClassifying_at_polynomialEvalPrime F' G' hFG' t
  have hxRange : x ∈ Set.range b := by
    refine ⟨polynomialEvalPrime 1, ?_⟩
    rw [hm, nestedHilbertClassifying_congr K _ hFG hFone hGone, hClass]
    exact pointOfClosedPoint_apply π x hx _
  have hbIrred : IsIrreducible (Set.range b) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ b.continuous.continuousOn
  obtain ⟨C, hC, hRangeC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hbIrred
  obtain ⟨A, hA, hmA, y, hyA, hyU⟩ := monomialFlag_exists_irreducibleSet_meets_distinct K
    (F'.baseChange (Polynomial.evalRingHom 0)) (G'.baseChange (Polynomial.evalRingHom 0))
    (Ideal.map_mono hFG') (ferrersDiagram F.ideal) (ferrersDiagram G.ideal) hD hE hFzero hGzero
  obtain ⟨D, hCompD, hRangeD⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hA
  let : IsDomain ((N).presheaf.stalk m) := isDomain_stalk_of_smooth_over_field π m
  have hmD : m ∈ A := by
    change b (polynomialEvalPrime 0) ∈ A
    rwa [hm 0]
  have hEq : D = C := component_eq_of_mem_of_stalk_domain m hCompD hC
    (hRangeD hmD) (hRangeC ⟨_, rfl⟩)
  exact closure_mono Set.inter_subset_right
    (subset_closure_inter_of_isPreirreducible_of_isOpen hC.1.2 (U).2
      ⟨y, hEq ▸ hRangeD hyA, hyU⟩ (hRangeC hxRange))

end QtSelection.Geometry.MonomialChart.Atlas
