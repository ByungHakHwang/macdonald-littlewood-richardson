import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.TripleChartOpen
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothChart

/-!
# The graph quotient in a specified triple Ferrers chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Algebra.TensorProduct

set_option maxSynthPendingDepth 4

variable (K : Type u) [Field K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "A" => TripleChartRing K D E F
local notation "X" => globalUnionGraphClosure K hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "c" => chartTripleInclusion K D E F hn hm h
local notation "πY" => pullback.snd (inputPairToBase K hn hm) (ferrersToBase K h) ≫ ferrersToBase K h
local notation "πX" => globalUnionGraphClosureToBase K hn hm h

@[reassoc] theorem chartTripleInclusion_over_base : c ≫ (πY) = Spec.algebraMap K A := by
  rw [← Category.assoc, chartTripleInclusion_snd, Category.assoc]
  change Spec.map _ ≫ (ferrersChartInclusion K h F ≫ ferrersToBase K h) = _
  rw [chartInGlued_comp_gluedToBase]
  let r : CoordinateRing K (ferrersWords F) →ₐ[K] A := includeRight
  change Spec.map (CommRingCat.ofHom r.toRingHom) ≫
    Spec.algebraMap K (CoordinateRing K (ferrersWords F)) = Spec.algebraMap K A
  rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  apply congrArg Spec.map
  ext k
  exact r.commutes k

/-- A specified affine chart in the ambient triple cuts out a quotient
chart of the actual graph closure. An ambient point in the specified
chart lifts to this graph chart whenever its given graph point maps to it. -/
theorem exists_graphTripleChartQuotient :
    ∃ (I : Ideal A) (b : Spec (CommRingCat.of (A ⧸ I)) ⟶ X),
      IsOpenImmersion b ∧
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ c = b ≫ j ∧
      b ≫ (πX) = Spec.algebraMap K (A ⧸ I) ∧
      ∀ {W : Scheme.{u}} (z : W ⟶ X) (v : W ⟶ Spec (CommRingCat.of A)),
        v ≫ c = z ≫ j →
        ∃ w : W ⟶ Spec (CommRingCat.of (A ⧸ I)),
          w ≫ b = z ∧ w ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = v := by
  have hClosed : IsClosedImmersion (pullback.snd (j) (c)) := inferInstance
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp hClosed
  let b := e.inv ≫ pullback.fst j c
  let Q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hQ : e.inv ≫ pullback.snd j c = Q := by
    rw [he, Iso.inv_hom_id_assoc]
  have hComm : Q ≫ c = b ≫ j := by
    rw [← hQ, Category.assoc, ← pullback.condition, ← Category.assoc]
  have hBase : b ≫ (πX) = Spec.algebraMap K (A ⧸ I) := by
    change b ≫ j ≫ (πY) = _
    rw [← Category.assoc, ← hComm, Category.assoc, chartTripleInclusion_over_base]
    exact spec_algebraMap_comp K A (A ⧸ I)
  refine ⟨I, b, inferInstance, hComm, hBase, ?_⟩
  intro W z v hz
  let l := pullback.lift z v hz.symm
  refine ⟨l ≫ e.hom, ?_, ?_⟩
  · rw [Category.assoc, show b = e.inv ≫ pullback.fst j c from rfl, Iso.hom_inv_id_assoc]
    exact pullback.lift_fst _ _ _
  · change (l ≫ e.hom) ≫ Q = v
    rw [Category.assoc, ← hQ, Iso.hom_inv_id_assoc]
    exact pullback.lift_snd _ _ _

end QtSelection.Geometry.MonomialChart.Atlas
