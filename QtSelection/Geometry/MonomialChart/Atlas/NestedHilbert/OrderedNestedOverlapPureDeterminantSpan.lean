import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapDeterminantGenerators

/-!
# Pure tensor determinant generators on the common Ferrers open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem span_range_tmul_of_span_range {R S A B C : Type*} [CommRing R] [CommRing S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module S C]
    (f : A ⊗[R] B →+ C) (hf : Submodule.span S (Set.range f) = ⊤) :
    Submodule.span S (Set.range fun x : A × B ↦ f (x.1 ⊗ₜ[R] x.2)) = ⊤ := by
  let M := Submodule.span S (Set.range fun x : A × B ↦ f (x.1 ⊗ₜ[R] x.2))
  apply le_antisymm le_top
  rw [← hf]
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  change f z ∈ M
  induction z using TensorProduct.inductionOn with
  | tmul a b => exact Submodule.subset_span ⟨(a, b), rfl⟩
  | add x y hx hy => rw [map_add]; exact M.add_mem hx hy

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "R[" D "," E "]" => nestedChartRing K D E
local notation "A[" D "," E "]" => nestedOrderedChartTensorRing K D E
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "j[" D "," E "]" => nestedChartToGlobal K D E hn hm
local notation "Q₂[" D "," E "]" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  (orderedNestedTensorChartBasePoint K k D E ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "H[" D "," E "]" => ModuleCat.of (R[D,E])
  (Module.Dual (R[D,E]) (⋀[R[D,E]]^((k + 1) + 1) (MvPolynomial PlaneVar (R[D,E]) ⧸ (Q₂[D,E]).ideal)))
local notation "V" => (j[D,E]).opensRange ⊓ (j[D',E']).opensRange
local notation "g₁" => orderedNestedOverlapDeterminantGenerator_first K k D E D' E'
local notation "g₂" => orderedNestedOverlapDeterminantGenerator_second K k D E D' E'
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The first chart's pure-tensor determinant generators span the
actual section module over the common affine open. -/
theorem orderedNestedOverlapDeterminantGenerator_first_span_tmul :
    Submodule.span Γ(N, V) (Set.range fun z : A[D,E] × H[D,E] ↦ (g₁) (z.1 ⊗ₜ[R[D,E]] z.2)) = ⊤ := by
  let f : (A[D,E]) ⊗[R[D,E]] (H[D,E]) →+ Γ(G, V) :=
    { toFun := (g₁)
      map_zero' := by simp only [orderedNestedOverlapDeterminantGenerator_first,
        orderedCanonicalDualChartDeterminantGenerator, affineDeterminantPullbackGenerator, map_zero]
      map_add' := fun _ _ ↦ by simp only [orderedNestedOverlapDeterminantGenerator_first,
        orderedCanonicalDualChartDeterminantGenerator, affineDeterminantPullbackGenerator, map_add] }
  exact span_range_tmul_of_span_range f
    (orderedNestedOverlapDeterminantGenerator_first_span K k D E D' E')

/-- The second chart's pure-tensor determinant generators span the
same section module. -/
theorem orderedNestedOverlapDeterminantGenerator_second_span_tmul :
    Submodule.span Γ(N, V) (Set.range fun z : A[D',E'] × H[D',E'] ↦ (g₂) (z.1 ⊗ₜ[R[D',E']] z.2)) = ⊤ := by
  let f : (A[D',E']) ⊗[R[D',E']] (H[D',E']) →+ Γ(G, V) :=
    { toFun := (g₂)
      map_zero' := by simp only [orderedNestedOverlapDeterminantGenerator_second,
        orderedCanonicalDualChartDeterminantGenerator, affineDeterminantPullbackGenerator, map_zero]
      map_add' := fun _ _ ↦ by simp only [orderedNestedOverlapDeterminantGenerator_second,
        orderedCanonicalDualChartDeterminantGenerator, affineDeterminantPullbackGenerator, map_add] }
  exact span_range_tmul_of_span_range f
    (orderedNestedOverlapDeterminantGenerator_second_span K k D E D' E')

end QtSelection.Geometry.MonomialChart.Atlas
