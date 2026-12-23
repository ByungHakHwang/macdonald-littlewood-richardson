import QtSelection.Geometry.Character.AffineStalkConormal
import QtSelection.Geometry.Character.ActualMonomialConormalFiber

/-!
# The normal–conormal comparison in the original graph stalks

At a smooth monomial graph point, the original defining ideal and the
actual graph tangent subspace give the same conormal space, with compatible
rational evaluation and dual-number tangent coordinates.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Replication

universe u

set_option maxSynthPendingDepth 4

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "Γ" => globalUnionGraphClosure K hn hm hsum
local notation "G" => globalUnionGraphMap K hn hm hsum
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum
local notation "πY" => pullback.snd (inputPairToBase K hn hm) (ferrersToBase K hsum) ≫ ferrersToBase K hsum
local notation "L" => monomialFerrersIndexOfCard (D Role.left) (And.left h)
local notation "M" => monomialFerrersIndexOfCard (D Role.right) (And.left (And.right h))
local notation "N" => monomialFerrersIndexOfCard (D Role.output) (And.right (And.right h))
local notation "A" => TripleChartRing K L M N
local notation "c" => chartTripleInclusion K L M N hn hm hsum

set_option maxHeartbeats 1200000 in
/-- At a smooth monomial graph point the conormal fiber of the literal
ambient-to-graph stalk map is dual to the actual normal tangent space. -/
theorem exists_actualMonomialStalkConormalPresentation
    (z : Spec (CommRingCat.of K) ⟶ Γ)
    (hz : z ≫ (G).imageι = globalGraphMonomialPoint K D hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus) :
    ∃ V : Submodule K (DiagramTangentFamily K D),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
      StalkConormalPresentation (G).imageι (π) (πY) z V
        (globalGraphTangentFamilyPoint K D hn hm h) := by
  obtain ⟨I, s, b, e, V, τ, F, hT, hR, hb, hq, hp, hbBase, hImm, hzLift, he, hV, hτ, hF⟩ :=
    exists_actualMonomialConormalFiber_geometric K D hn hm h z hz hSmooth
  let T := Localization.Away s
  let R := Localization.Away (Ideal.Quotient.mk I s)
  let p : A →ₐ[K] T := IsScalarTower.toAlgHom K A T
  let q : T →ₐ[K] R := quotientAway (Ideal.Quotient.mkₐ K I) s
  let i := Spec.map (CommRingCat.ofHom p.toRingHom) ≫ c
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom p.toRingHom)) := hp
  let : IsOpenImmersion i := inferInstance
  let : IsOpenImmersion b := hb
  have hiBase : i ≫ (πY) = Spec.algebraMap K T := by
    change Spec.map (CommRingCat.ofHom p.toRingHom) ≫ c ≫ (πY) = _
    rw [chartTripleInclusion_over_base, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact p.commutes x
  have hImm' : Spec.map (CommRingCat.ofHom q.toRingHom) ≫ i = b ≫ (G).imageι := by
    change Spec.map (CommRingCat.ofHom q.toRingHom) ≫
      Spec.map (CommRingCat.ofHom p.toRingHom) ≫ c = _
    rw [← Category.assoc, ← Spec.map_comp]
    exact hImm.symm
  have hLocal := affineOpenSquare_stalkConormalPresentation (G).imageι (π) (πY) V
    (globalGraphTangentFamilyPoint K D hn hm h) i b hiBase hbBase q hq hImm' e τ F hτ hF
  exact ⟨V, hV, hzLift ▸ hLocal⟩

end QtSelection.Geometry.Character
