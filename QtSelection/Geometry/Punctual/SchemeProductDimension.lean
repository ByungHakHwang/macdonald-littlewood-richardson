import QtSelection.Geometry.Punctual.AffineProductDimension
import QtSelection.Geometry.Punctual.OpenCoverDimension
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Dimension of relative products of schemes over a field
-/

namespace QtSelection.Geometry.Punctual

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

variable {K : Type u} [Field K]

private theorem topologicalKrullDim_affinePullback_le {A B : CommRingCat.{u}}
    (f : Spec A ⟶ Spec (.of K)) (g : Spec B ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    topologicalKrullDim (pullback (C := Scheme) f g) ≤
      topologicalKrullDim (Spec A) + topologicalKrullDim (Spec B) := by
  let a : Algebra K A := (Spec.preimage f).hom.toAlgebra
  let b : Algebra K B := (Spec.preimage g).hom.toAlgebra
  have hf : Spec.map (CommRingCat.ofHom (algebraMap K A)) = f := Spec.map_preimage f
  have hg : Spec.map (CommRingCat.ofHom (algebraMap K B)) = g := Spec.map_preimage g
  let hA : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (hf.symm ▸ inferInstanceAs (LocallyOfFiniteType f)))
  let hB : Algebra.FiniteType K B := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (hg.symm ▸ inferInstanceAs (LocallyOfFiniteType g)))
  let e := pullback.congrHom hf.symm hg.symm ≪≫ pullbackSpecIso K A B
  have hDim₁ : topologicalKrullDim (pullback (C := Scheme) f g) = ringKrullDim (A ⊗[K] B) :=
    (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  have hDim₂ : topologicalKrullDim (Spec A) = ringKrullDim A :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A
  have hDim₃ : topologicalKrullDim (Spec B) = ringKrullDim B :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim B
  rw [hDim₁, hDim₂, hDim₃]
  exact ringKrullDim_tensorProduct_le (K := K)

/-- The dimension of the fibre product of schemes locally of finite type
over a field is at most the sum of their dimensions. -/
theorem topologicalKrullDim_pullback_le {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    topologicalKrullDim (pullback (C := Scheme) f g) ≤ topologicalKrullDim X + topologicalKrullDim Y := by
  let 𝒰 := X.affineOpenCover
  let 𝒱 := Y.affineOpenCover
  let 𝒲 : (pullback f g).OpenCover := Scheme.Pullback.openCoverOfLeftRight 𝒰.openCover 𝒱.openCover f g
  let W (i : 𝒲.I₀) : 𝒲.X i → pullback (C := Scheme) f g := 𝒲.f i
  have hOpen (i : 𝒲.I₀) : Topology.IsOpenEmbedding (W i) := by
    let : IsOpenImmersion (𝒲.f i) := 𝒲.map_prop i
    exact (𝒲.f i).isOpenEmbedding
  have hCover (x : pullback (C := Scheme) f g) : ∃ i, ∃ z, W i z = x := 𝒲.exists_eq x
  rw [topologicalKrullDim_eq_iSup_of_openCover W hOpen hCover]
  refine iSup_le ?_
  rintro ⟨i, j⟩
  let : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  let : IsOpenImmersion (𝒱.f j) := 𝒱.map_prop j
  change topologicalKrullDim (pullback (C := Scheme) (𝒰.f i ≫ f) (𝒱.f j ≫ g)) ≤ _
  refine (topologicalKrullDim_affinePullback_le _ _).trans ?_
  have hi : topologicalKrullDim (Spec (𝒰.X i)) ≤ topologicalKrullDim X :=
    (𝒰.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le
  have hj : topologicalKrullDim (Spec (𝒱.X j)) ≤ topologicalKrullDim Y :=
    (𝒱.f j).isOpenEmbedding.isInducing.topologicalKrullDim_le
  exact add_le_add hi hj

end QtSelection.Geometry.Punctual
