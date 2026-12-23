import QtSelection.Geometry.Punctual.AffineIntegralProduct
import QtSelection.Geometry.Punctual.IntegralOpenDimension
import QtSelection.Geometry.Punctual.SchemeProductDimension
import QtSelection.Geometry.ReducedSchemeProduct
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Products of integral schemes over an algebraically closed field

A product of nonempty affine charts embeds as a dense open into the product
scheme. The affine product is integral, and its dimension is the sum of the
dimensions of the two charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.Punctual

universe u

variable (K : Type u) [Field K] [IsAlgClosed K]

private theorem integral_affinePullback {A B : CommRingCat.{u}} [IsDomain A] [IsDomain B]
    (f : Spec A ⟶ Spec (.of K)) (g : Spec B ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    IsIntegral (pullback f g) ∧
      topologicalKrullDim (pullback (C := Scheme) f g) =
        topologicalKrullDim (Spec A) + topologicalKrullDim (Spec B) := by
  let : Algebra K A := (Spec.preimage f).hom.toAlgebra
  let : Algebra K B := (Spec.preimage g).hom.toAlgebra
  have hf : Spec.map (CommRingCat.ofHom (algebraMap K A)) = f := Spec.map_preimage f
  have hg : Spec.map (CommRingCat.ofHom (algebraMap K B)) = g := Spec.map_preimage g
  let : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (hf.symm ▸ inferInstanceAs (LocallyOfFiniteType f)))
  let : Algebra.FiniteType K B := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (hg.symm ▸ inferInstanceAs (LocallyOfFiniteType g)))
  let e := pullback.congrHom hf.symm hg.symm ≪≫ pullbackSpecIso K A B
  let : IsDomain (A ⊗[K] B) := isDomain_tensorProduct_of_finiteType K A B
  refine ⟨IsIntegral.of_isIso e.inv, ?_⟩
  have h : topologicalKrullDim (pullback (C := Scheme) f g) = ringKrullDim (A ⊗[K] B) :=
    (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  rw [h, ringKrullDim_tensorProduct_eq K A B]
  exact congrArg₂ (· + ·) (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).symm
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim B).symm

/-- The product of two integral schemes locally of finite type over an
algebraically closed field is integral, and their dimensions add. -/
theorem integral_pullback_and_dimension {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    IsIntegral (pullback f g) ∧ topologicalKrullDim (pullback (C := Scheme) f g) =
      topologicalKrullDim X + topologicalKrullDim Y := by
  let x : X := Nonempty.some inferInstance
  let y : Y := Nonempty.some inferInstance
  let 𝒰 := X.affineOpenCover
  let 𝒱 := Y.affineOpenCover
  let i := 𝒰.idx x
  let j := 𝒱.idx y
  let a := 𝒰.f i
  let b := 𝒱.f j
  let : IsOpenImmersion a := 𝒰.map_prop i
  let : IsOpenImmersion b := 𝒱.map_prop j
  let : Nonempty (Spec (𝒰.X i)) := ⟨(𝒰.covers x).choose⟩
  let : Nonempty (Spec (𝒱.X j)) := ⟨(𝒱.covers y).choose⟩
  let : Nontrivial (𝒰.X i) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨(𝒰.covers x).choose⟩
  let : Nontrivial (𝒱.X j) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨(𝒱.covers y).choose⟩
  let : IsDomain (𝒰.X i) := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion a)
  let : IsDomain (𝒱.X j) := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion b)
  let v : pullback (a ≫ f) (b ≫ g) ⟶ pullback f g :=
    pullback.map (a ≫ f) (b ≫ g) f g a b (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  let : IsOpenImmersion v := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (f := a ≫ f) (g := b ≫ g) (inferInstance : IsOpenImmersion a)
      (inferInstance : IsOpenImmersion b) rfl rfl
  obtain ⟨hIntegral, hDim⟩ := integral_affinePullback K (a ≫ f) (b ≫ g)
  let : IsIntegral (pullback (a ≫ f) (b ≫ g)) := hIntegral
  have hRangeA : Dense (Set.range a) :=
    a.isOpenEmbedding.isOpen_range.dense ⟨a (Nonempty.some inferInstance), ⟨_, rfl⟩⟩
  have hRangeB : Dense (Set.range b) :=
    b.isOpenEmbedding.isOpen_range.dense ⟨b (Nonempty.some inferInstance), ⟨_, rfl⟩⟩
  have hDense : Dense (Set.range v) := by
    change Dense (Set.range (pullback.map (a ≫ f) (b ≫ g) f g a b (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)))
    rw [Scheme.Pullback.range_map]
    exact (hRangeA.preimage (pullback.fst f g).isOpenMap).inter_of_isOpen_left
      (hRangeB.preimage (pullback.snd f g).isOpenMap)
      (a.isOpenEmbedding.isOpen_range.preimage (pullback.fst f g).continuous)
  have hIrred : IsIrreducible (Set.range v) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image v v.continuous.continuousOn
  let : IrreducibleSpace (pullback (C := Scheme) f g) := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible Set.univ
    rw [← hDense.closure_eq]
    exact hIrred.closure
  let : IsReduced (pullback f g) := Geometry.isReduced_pullback_of_locallyOfFiniteType f g
  refine ⟨isIntegral_of_irreducibleSpace_of_isReduced _, le_antisymm
    (topologicalKrullDim_pullback_le f g) ?_⟩
  rw [← topologicalKrullDim_spec_eq_of_isOpenImmersion K f a,
    ← topologicalKrullDim_spec_eq_of_isOpenImmersion K g b, ← hDim]
  exact v.isOpenEmbedding.isInducing.topologicalKrullDim_le

end QtSelection.Geometry.Punctual
