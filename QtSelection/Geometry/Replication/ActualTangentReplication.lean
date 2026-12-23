import QtSelection.Geometry.Replication.ActualTangentSubmodule
import QtSelection.Geometry.Replication.GraphTangentTorus
import QtSelection.Geometry.Replication.GraphTangentSectorRanks
import QtSelection.Geometry.Replication.Exponents

/-!
# Horizontal replication of the actual smooth graph tangent subspaces

The subspaces are extracted from genuine scheme tangent lifts, and the
proof decomposes their original tangents using the diagonal torus action.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TrivSqZeroExt

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent

universe u


variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {n m N : ℕ} (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m)
variable (h : GraphDiagramSizes D n m) (hN : 0 < N)

local notation "Dₙ" => (fun i ↦ stretch N (D i))
local notation "hnₙ" => Nat.mul_pos hN hn
local notation "hmₙ" => Nat.mul_pos hN hm
local notation "hₙ" => GraphDiagramSizes.stretch h N
local notation "hsum" => Nat.add_pos_left hn m
local notation "hsumₙ" => Nat.add_pos_left hnₙ (N * m)

omit [IsAlgClosed K] [CharZero K] in
/-- Horizontal replication carries the monomial triple to the stretched
monomial triple, by specialization of the actual ambient tangent map. -/
theorem globalGraphMonomialPoint_horizontal :
    globalGraphMonomialPoint K D hn hm h ≫ horizontalUnionGraphAmbientMorphism K hN hn hm =
      globalGraphMonomialPoint K Dₙ hnₙ hmₙ hₙ := by
  let r := Spec.map (CommRingCat.ofHom (fstHom K K K).toRingHom)
  let p := globalGraphTangentFamilyPoint K D hn hm h (0 : DiagramTangentFamily K D)
  have hp : r ≫ p = globalGraphMonomialPoint K D hn hm h :=
    globalGraphTangentFamilyPoint_specialFiber K D hn hm h _
  rw [← hp, Category.assoc]
  change r ≫ (globalGraphTangentFamilyPoint K D hn hm h _ ≫
    horizontalUnionGraphAmbientMorphism K hN hn hm) = _
  rw [globalGraphTangentFamilyPoint_horizontal K D hn hm h hN,
    globalGraphTangentFamilyPoint_specialFiber]

omit [IsAlgClosed K] [CharZero K] in
/-- The horizontal image of a genuine lift of the monomial point is a
genuine lift of the stretched point on the graph closure. -/
theorem horizontalUnionGraphClosureMorphism_monomialPoint_factor
    (z : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm hsum)
    (hz : z ≫ (globalUnionGraphMap K hn hm hsum).imageι = globalGraphMonomialPoint K D hn hm h) :
    (z ≫ horizontalUnionGraphClosureMorphism K hN hn hm) ≫
        (globalUnionGraphMap K hnₙ hmₙ hsumₙ).imageι =
      globalGraphMonomialPoint K Dₙ hnₙ hmₙ hₙ := by
  rw [Category.assoc, horizontalUnionGraphClosureMorphism_imageι, ← Category.assoc, hz,
    globalGraphMonomialPoint_horizontal K D hn hm h hN]

omit [IsAlgClosed K] in
private theorem actualGraphTangentSubmodule_eq_span
    (V : Submodule K (DiagramTangentFamily K D))
    (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) :
    V = Submodule.span K {φ | φ ∈ V ∧ ∃ u v : ℤ, φ ∈ tangentFamilySector K D u v} := by
  let : Infinite K := Infinite.of_injective (fun r : ℕ ↦ (r : K)) Nat.cast_injective
  refine le_antisymm ?_ (Submodule.span_le.mpr fun φ hφ ↦ hφ.1)
  intro φ hφ
  rw [← sum_tangentFamilyDegreeProject K D φ]
  apply Submodule.sum_mem
  intro d _
  refine Submodule.subset_span ⟨?_, ⟨d.1.1, d.1.2, tangentFamilyDegreeProject_mem_sector K D d.1 φ⟩⟩
  exact tangentFamilyDegreeProject_mem_of_scaleTangentFamily_stable K D V
    (fun a b ψ hψ => (hV _).mpr
      (GlobalGraphTangentLifts.torus K hn hm D h a b ((hV ψ).mp hψ))) d.1 hφ

/-- At smooth monomial points before and after horizontal stretch, the
actual graph tangent is the direct sum of the original graph tangent over
all horizontal residues. The Euler hook table therefore repeats by residue. -/
theorem exists_replicated_actualGraphTangentSubspaces
    (z : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm hsum)
    (zN : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hnₙ hmₙ hsumₙ)
    (hzFactor : z ≫ (globalUnionGraphMap K hn hm hsum).imageι = globalGraphMonomialPoint K D hn hm h)
    (hzNFactor : zN ≫ (globalUnionGraphMap K hnₙ hmₙ hsumₙ).imageι =
      globalGraphMonomialPoint K Dₙ hnₙ hmₙ hₙ)
    (hz : z (default : PrimeSpectrum K) ∈ (globalUnionGraphClosureToBase K hn hm hsum).smoothLocus)
    (hzN : zN (default : PrimeSpectrum K) ∈ (globalUnionGraphClosureToBase K hnₙ hmₙ hsumₙ).smoothLocus) :
    ∃ (V : Submodule K (DiagramTangentFamily K D))
      (W : Submodule K (DiagramTangentFamily K Dₙ)),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
      (∀ ψ, ψ ∈ W ↔ GlobalGraphTangentLifts K Dₙ hnₙ hmₙ hₙ ψ) ∧
      replicatedTangentSubspace K D hN V = W ∧
      eulerHookTable K Dₙ W = replicateHookTable N (eulerHookTable K D V) := by
  obtain ⟨V, hV, hVdim⟩ := exists_globalGraphTangentSubmodule_of_smooth K D hn hm h z hzFactor hz
  obtain ⟨W, hW, hWdim⟩ := exists_globalGraphTangentSubmodule_of_smooth
    K Dₙ hnₙ hmₙ hₙ zN hzNFactor hzN
  have hDim : Module.finrank K W = N * Module.finrank K V := by
    rw [hWdim, hVdim, ← Nat.mul_add]
    ac_rfl
  have he := replicatedTangentSubspace_eq_of_graph_weight_span K D hn hm h hN V W hV hW
    (actualGraphTangentSubmodule_eq_span K D hn hm h V hV) hDim
  exact ⟨V, W, hV, hW, he, eulerHookTable_replication_of_subspace_eq K D hN V W he⟩

end QtSelection.Geometry.Replication
