import QtSelection.Geometry.Character.ActualGraphSmoothTripleQuotient
import QtSelection.Geometry.Character.ActualPointConormal

/-!
# A smooth monomial point and its algebraic conormal fiber

The chosen triple Hilbert chart presents the actual graph closure by a
smooth local quotient. The specialization of its defining ideal is the
dual of the normal tangent quotient in the named monomial coordinates.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Replication TraceBridge

universe u

set_option maxSynthPendingDepth 4

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "Γ" => globalUnionGraphClosure K hn hm hsum
local notation "G" => globalUnionGraphMap K hn hm hsum
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum
local notation "L" => monomialFerrersIndexOfCard (D Role.left) (And.left h)
local notation "M" => monomialFerrersIndexOfCard (D Role.right) (And.left (And.right h))
local notation "N" => monomialFerrersIndexOfCard (D Role.output) (And.right (And.right h))
local notation "A" => TripleChartRing K L M N
local notation "c" => chartTripleInclusion K L M N hn hm hsum

set_option maxHeartbeats 1500000 in
/-- A smooth point of the actual monomial graph has a smooth affine quotient
presentation whose conormal fiber evaluates on the actual normal tangent
space. -/
theorem exists_actualMonomialConormalFiber_geometric
    (z : Spec (CommRingCat.of K) ⟶ Γ)
    (hz : z ≫ (G).imageι = globalGraphMonomialPoint K D hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus) :
    ∃ (I : Ideal A) (s : A),
      let T := Localization.Away s
      let R := Localization.Away (Ideal.Quotient.mk I s)
      let p : A →ₐ[K] T := IsScalarTower.toAlgHom K A T
      let q : T →ₐ[K] R := quotientAway (Ideal.Quotient.mkₐ K I) s
      ∃ (b : Spec (CommRingCat.of R) ⟶ Γ) (e : R →ₐ[K] K)
        (V : Submodule K (DiagramTangentFamily K D))
        (τ : PointDerivation (e.comp q) ≃ₗ[K] DiagramTangentFamily K D)
        (F : PointConormalFiber q e ≃ₗ[K] Module.Dual K (DiagramTangentFamily K D ⧸ V)),
        Algebra.FormallySmooth K T ∧ Algebra.IsStandardSmooth K R ∧
        IsOpenImmersion b ∧ Function.Surjective q ∧
        IsOpenImmersion (Spec.map (CommRingCat.ofHom p.toRingHom)) ∧
        b ≫ π = Spec.algebraMap K R ∧
        b ≫ (G).imageι = Spec.map (CommRingCat.ofHom (q.comp p).toRingHom) ≫ c ∧
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b = z ∧
        e.comp (q.comp p) = monomialTripleChartPoint K D h ∧
        (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
        (∀ d : PointDerivation (e.comp q),
          Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q) d).toRingHom) ≫
            Spec.map (CommRingCat.ofHom p.toRingHom) ≫ c =
              globalGraphTangentFamilyPoint K D hn hm h (τ d)) ∧
        ∀ (d : PointDerivation (e.comp q)) (r : K) (x : RingHom.ker q.toRingHom),
          let : Algebra T K := (e.comp q).toRingHom.toAlgebra
          F (r ⊗ₜ[T] x) (V.mkQ (τ d)) = r * d x := by
  let v := monomialTripleChartPoint K D h
  have hFactor : Spec.map (CommRingCat.ofHom v.toRingHom) ≫ c = z ≫ (G).imageι :=
    (monomialTripleChartPoint_factor K D h hn hm).trans hz.symm
  have hQuot := exists_actualGraphSmoothTripleQuotient K L M N hn hm hsum z v hFactor hSmooth
  obtain ⟨I, s, hQuot⟩ := hQuot
  obtain ⟨b, e, hT, hR, hb, hq, hp, hbBase, hImm, hzLift, he⟩ := hQuot
  let T := Localization.Away s
  let R := Localization.Away (Ideal.Quotient.mk I s)
  let p : A →ₐ[K] T := IsScalarTower.toAlgHom K A T
  let q : T →ₐ[K] R := quotientAway (Ideal.Quotient.mkₐ K I) s
  let : Algebra.FormallySmooth K T := hT
  let : Algebra.IsStandardSmooth K R := hR
  let : IsOpenImmersion b := hb
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom p.toRingHom)) := hp
  have heMono : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b ≫ (G).imageι =
      globalGraphMonomialPoint K D hn hm h := by
    rw [← Category.assoc, hzLift, hz]
  have hFamilies := hImm.trans (specMap_chartTripleInclusion K L M N hn hm hsum (q.comp p))
  have hConormal :=
    exists_actualPointConormalEquiv_geometric K D hn hm h p q e hq b hFamilies hbBase heMono
  obtain ⟨V, τ, F, hV, hτ, hF⟩ := hConormal
  exact ⟨I, s, b, e, V, τ, F, hT, hR, hb, hq, hp, hbBase, hImm, hzLift, he, hV, hτ, hF⟩

end QtSelection.Geometry.Character
