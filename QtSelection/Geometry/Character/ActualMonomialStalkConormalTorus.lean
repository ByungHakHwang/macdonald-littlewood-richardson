import QtSelection.Geometry.Character.ActualMonomialStalkConormal
import QtSelection.Geometry.Character.ActualGraphStalkAlgebra
import QtSelection.Geometry.Character.ActualConormalTorus
import QtSelection.Geometry.StalkBaseAlgebraUniqueness

/-!
# The conormal pairing for the actual stalk torus action

The geometric normal tangent quotient of a smooth monomial graph point
identifies the literal stalk conormal with its dual. This identification
intertwines the original torus automorphisms.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Replication TraceBridge

universe u

set_option maxSynthPendingDepth 4

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "Γ" => globalUnionGraphClosure K hn hm hsum
local notation "Y" => unionGraphAmbient K hn hm hsum
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm hsum)
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum
local notation "πY" => pullback.snd (inputPairToBase K hn hm) (ferrersToBase K hsum) ≫ ferrersToBase K hsum
local notation "cp" => IsLocalRing.closedPoint K
local notation "M" => DiagramTangentFamily K D

/-- The point conormal comparison uses the actual stalks, their
structural scalar algebras, and the literal rational evaluation. -/
theorem exists_actualMonomialStalkConormalEquiv
    (z : Spec (CommRingCat.of K) ⟶ Γ)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus) :
    let S := ambientStalkAtGraphPoint K hn hm hsum z
    let : Algebra K S := actualAmbientStalkAlgebra K hn hm z
    let : Algebra K ((Γ).presheaf.stalk (z cp)) := actualGraphStalkAlgebra K hn hm z
    let f := actualAmbientToGraphStalk K hn hm z
    let e := actualGraphStalkPointAlgebraHom K D hn hm h z hz
    ∃ (V : Submodule K M) (τ : PointDerivation (e.comp f) ≃ₗ[K] M)
      (c : PointConormalFiber f e ≃ₗ[K] Module.Dual K (M ⧸ V)),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
      (∀ d : PointDerivation (e.comp f),
        Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp f) d).toRingHom) ≫
          (Y).fromSpecStalk (j (z cp)) = globalGraphTangentFamilyPoint K D hn hm h (τ d)) ∧
      ∀ (d : PointDerivation (e.comp f)) (s : K) (r : RingHom.ker f.toRingHom),
        let : Algebra S K := (e.comp f).toRingHom.toAlgebra
        c (s ⊗ₜ[S] r) (V.mkQ (τ d)) = s * d r := by
  obtain ⟨V, hV, H⟩ := exists_actualMonomialStalkConormalPresentation K D hn hm h z hz hSmooth
  obtain ⟨aK, bK, f, e, τ, c, hf, he, _, hA, hB, hτ, hc⟩ := H
  have haK : aK = actualAmbientStalkAlgebra K hn hm z :=
    algebra_eq_toAlgebra_structureStalkMap (πY) (j (z cp)) aK hA
  have hbK : bK = actualGraphStalkAlgebra K hn hm z :=
    algebra_eq_toAlgebra_structureStalkMap (π) (z cp) bK hB
  subst aK bK
  let : Algebra K (ambientStalkAtGraphPoint K hn hm hsum z) :=
    actualAmbientStalkAlgebra K hn hm z
  let : Algebra K ((Γ).presheaf.stalk (z cp)) := actualGraphStalkAlgebra K hn hm z
  have hf' : f = actualAmbientToGraphStalk K hn hm z := AlgHom.toRingHom_injective hf
  have he' : e = actualGraphStalkPointAlgebraHom K D hn hm h z hz :=
    AlgHom.toRingHom_injective he
  subst f e
  exact ⟨V, τ, c, hV, hτ, hc⟩

/-- The conormal comparison conjugates every torus action on the actual
defining ideal fiber to the dual action on the normal tangent quotient. -/
theorem exists_actualMonomialStalkConormalTorusEquiv
    (z : Spec (CommRingCat.of K) ⟶ Γ)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus) :
    let S := ambientStalkAtGraphPoint K hn hm hsum z
    let : Algebra K S := actualAmbientStalkAlgebra K hn hm z
    let : Algebra K ((Γ).presheaf.stalk (z cp)) := actualGraphStalkAlgebra K hn hm z
    let f := actualAmbientToGraphStalk K hn hm z
    let e := actualGraphStalkPointAlgebraHom K D hn hm h z hz
    ∃ (V : Submodule K M) (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ)
      (c : PointConormalFiber f e ≃ₗ[K] Module.Dual K (M ⧸ V)),
      ∀ a b : Kˣ,
        let σ := actualAmbientStalkTorusAlgEquiv K D hn hm h z a b hz
        let hp := actualAmbientStalkTorusAlgEquiv_fixed_point K D hn hm h z a b hz
        let hi := actualAmbientStalkTorusAlgEquiv_ker_iff K D hn hm h z a b hz
        c.toLinearMap ∘ₗ (pointConormalAutomorphism σ hp hi).toLinearMap =
          (actualNormalTorus K D hn hm h a b V hV).dualMap ∘ₗ c.toLinearMap := by
  obtain ⟨V, τ, c, hV, hτ, hc⟩ := exists_actualMonomialStalkConormalEquiv K D hn hm h z hz hSmooth
  let := actualAmbientStalkAlgebra K hn hm z
  let := actualGraphStalkAlgebra K hn hm z
  let f := actualAmbientToGraphStalk K hn hm z
  let e := actualGraphStalkPointAlgebraHom K D hn hm h z hz
  refine ⟨V, hV, c, ?_⟩
  intro a b
  let σ := actualAmbientStalkTorusAlgEquiv K D hn hm h z a b hz
  let hp := actualAmbientStalkTorusAlgEquiv_fixed_point K D hn hm h z a b hz
  let hi := actualAmbientStalkTorusAlgEquiv_ker_iff K D hn hm h z a b hz
  exact conormalEquiv_intertwines_actualNormalTorus K D hn hm h a b f e σ hp
    ((Y).fromSpecStalk (j (z cp))) τ V hV hi hτ
    (actualAmbientStalkTorusAlgEquiv_fromSpecStalk K D hn hm h z a b hz) c hc

end QtSelection.Geometry.Character
