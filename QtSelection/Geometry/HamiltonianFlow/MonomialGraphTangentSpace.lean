import QtSelection.Geometry.HamiltonianFlow.MonomialGraphChart

/-!
# The actual tangent subspace at any monomial graph point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart MonomialChart.Atlas MonomialChart.Representable Replication

universe u

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

variable (K : Type u) [Field K] {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (hs : GraphDiagramSizes D n m)

local notation "h" => Nat.add_pos_left hn m
local notation "L" => monomialFerrersIndexOfCard (D Role.left) (And.left hs)
local notation "Ridx" => monomialFerrersIndexOfCard (D Role.right) (And.left (And.right hs))
local notation "O" => monomialFerrersIndexOfCard (D Role.output) (And.right (And.right hs))
local notation "𝒜" => TripleChartRing K L Ridx O
local notation "Y" => globalUnionGraphClosure K hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)

/-- The tangent tuples lifting to a monomial graph point form a linear
subspace, including when smoothness at that point is unknown. -/
theorem exists_monomialGraphTangentSubmodule
    (z : Spec (CommRingCat.of K) ⟶ Y)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm hs) :
    ∃ V : Submodule K (DiagramTangentFamily K D),
      ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm hs φ := by
  obtain ⟨I, b, e, hOpen, hBase, hb, hzChart, _, _⟩ :=
    exists_affineChart_at_monomialGraphPoint K D hn hm hs z hz
  let : IsOpenImmersion b := hOpen
  let q : 𝒜 →ₐ[K] (𝒜 ⧸ I) := Ideal.Quotient.mkₐ K I
  let f : CoordinateRing K (ferrersWords L) →ₐ[K] (𝒜 ⧸ I) := q.comp hilbertTripleChartLeft
  let g : CoordinateRing K (ferrersWords Ridx) →ₐ[K] (𝒜 ⧸ I) := q.comp hilbertTripleChartRight
  let k : CoordinateRing K (ferrersWords O) →ₐ[K] (𝒜 ⧸ I) := q.comp hilbertTripleChartOutput
  have hChart : b ≫ j = familyTriplePoint (S := K) hn hm h
      (chartAffineFamily f (by simp)) (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp)) :=
    hb.trans (specMap_chartTripleInclusion K L Ridx O hn hm h q)
  have he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b ≫ j =
      globalGraphMonomialPoint K D hn hm hs := by
    rw [← Category.assoc, hzChart, hz]
  obtain ⟨F, _, hRange⟩ :=
    exists_range_globalGraphTangentLifts_at_chart K D hn hm hs f g k b hChart hBase e he
  exact ⟨LinearMap.range F, hRange⟩

end QtSelection.Geometry.HamiltonianFlow
