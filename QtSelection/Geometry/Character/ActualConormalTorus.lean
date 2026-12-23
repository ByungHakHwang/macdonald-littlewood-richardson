import QtSelection.Geometry.Character.PointConormalNaturality
import QtSelection.Geometry.Replication.ActualTangentSubmodule
import QtSelection.Geometry.Replication.GraphTangentTorus

/-!
# The torus action on the actual normal tangent quotient

A comparison compatible with dual-number points intertwines ambient
derivation pullback with the torus action on the three diagram tangents.
The pointwise conormal comparison then intertwines the dual actions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Replication TraceBridge

universe u

set_option maxSynthPendingDepth 4

variable (K : Type u) [Field K] {n m : ℕ}
  (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)
  (a b : Kˣ)

local notation "M" => DiagramTangentFamily K D
local notation "geom" => globalGraphTangentFamilyPoint K D hn hm h
local notation "scale" => scaleTangentFamily K D a b
local notation "action" => coordinateChangeUnionAmbient hn hm (namedScalePlaneEquiv K a b)

variable {T R : Type u} [CommRing T] [CommRing R] [Algebra K T] [Algebra K R]
  (q : T →ₐ[K] R) (e : R →ₐ[K] K) (σ : T ≃ₐ[K] T)
  (hp : (e.comp q).comp σ.toAlgHom = e.comp q)
  (i : Spec (CommRingCat.of T) ⟶ unionGraphAmbient K hn hm (Nat.add_pos_left hn m))
  (τ : PointDerivation (e.comp q) ≃ₗ[K] DiagramTangentFamily K D)

local notation "pull" => pullbackPointDerivation σ.toAlgHom hp

/-- Any identification of ambient point derivations with the three diagram
tangents that respects dual-number points carries the actual torus action. -/
theorem ambientPointTangentEquiv_intertwines_torus
    (hτ : ∀ d : PointDerivation (e.comp q),
      Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q) d).toRingHom) ≫ i =
        geom (τ d))
    (hi : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ i = i ≫ action)
    (d : PointDerivation (e.comp q)) :
    τ (pull d) = scale (τ d) := by
  have hD : dualPointOfDerivation (e.comp q) (pull d) =
      (dualPointOfDerivation (e.comp q) d).comp σ.toAlgHom := by
    apply AlgHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · exact (AlgHom.congr_fun hp x).symm
    · exact pullbackPointDerivation_apply σ.toAlgHom hp d x
  apply globalGraphTangentFamilyPoint_injective K D hn hm h
  rw [← hτ (pull d), hD, ← globalGraphTangentFamilyPoint_torus K hn hm D h a b, ← hτ d]
  change Spec.map (CommRingCat.ofHom σ.toRingHom ≫
    CommRingCat.ofHom (dualPointOfDerivation (e.comp q) d).toRingHom) ≫ i = _
  rw [Spec.map_comp, Category.assoc, hi, ← Category.assoc]

variable (V : Submodule K (DiagramTangentFamily K D)) (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ)

/-- The torus preserves actual graph tangents and acts on their quotient. -/
def actualNormalTorus : (M ⧸ V) →ₗ[K] (M ⧸ V) :=
  V.mapQ V scale fun φ hφ ↦ (hV _).mpr
    (GlobalGraphTangentLifts.torus K hn hm D h a b ((hV φ).mp hφ))

/-- Under the conormal pairing, the actual action on the defining ideal
fiber is the dual of the torus action on the actual normal quotient. -/
theorem conormalEquiv_intertwines_actualNormalTorus
    (hideal : ∀ x : T, q (σ x) = 0 ↔ q x = 0)
    (hτ : ∀ d : PointDerivation (e.comp q),
      Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q) d).toRingHom) ≫ i =
        geom (τ d))
    (hi : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ i = i ≫ action)
    (F : PointConormalFiber q e ≃ₗ[K] Module.Dual K (M ⧸ V))
    (hF : ∀ (d : PointDerivation (e.comp q)) (s : K) (x : RingHom.ker q.toRingHom),
      let : Algebra T K := (e.comp q).toRingHom.toAlgebra
      F (s ⊗ₜ[T] x) (V.mkQ (τ d)) = s * d x) :
    F.toLinearMap ∘ₗ (pointConormalAutomorphism σ hp hideal).toLinearMap =
      (actualNormalTorus K D hn hm h a b V hV).dualMap ∘ₗ F.toLinearMap := by
  let : Algebra T K := (e.comp q).toRingHom.toAlgebra
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  apply LinearMap.ext
  intro y
  obtain ⟨φ, rfl⟩ := V.mkQ_surjective y
  obtain ⟨d, rfl⟩ := τ.surjective φ
  change F (pointConormalAutomorphism σ hp hideal (s ⊗ₜ[T] x)) (V.mkQ (τ d)) =
    F (s ⊗ₜ[T] x) (V.mkQ (scale (τ d)))
  rw [pointConormalAutomorphism_tmul,
    ← ambientPointTangentEquiv_intertwines_torus K D hn hm h a b q e σ hp i τ hτ hi d,
    hF, hF, pullbackPointDerivation_apply]
  rfl

end QtSelection.Geometry.Character
