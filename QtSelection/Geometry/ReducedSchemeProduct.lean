import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties
import QtSelection.Geometry.ReducedTensorProduct

/-!
# Reduced products of schemes over an algebraically closed field

The product of reduced schemes over an algebraically closed field is
reduced if one factor is locally of finite type. The proof uses products
of affine open charts on the two factors.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]

private theorem isReduced_affinePullback {A B : CommRingCat.{u}}
    (f : Spec A ⟶ Spec (.of K)) (g : Spec B ⟶ Spec (.of K))
    [IsReduced (Spec A)] [IsReduced (Spec B)] [LocallyOfFiniteType f] :
    IsReduced (pullback f g) := by
  let a : Algebra K A := (Spec.preimage f).hom.toAlgebra
  let b : Algebra K B := (Spec.preimage g).hom.toAlgebra
  have hf : Spec.map (CommRingCat.ofHom (algebraMap K A)) = f := Spec.map_preimage f
  have hg : Spec.map (CommRingCat.ofHom (algebraMap K B)) = g := Spec.map_preimage g
  have hFinite : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) :=
    hf.symm ▸ inferInstanceAs (LocallyOfFiniteType f)
  let : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hFinite)
  let : _root_.IsReduced A := (affine_isReduced_iff A).mp inferInstance
  let : _root_.IsReduced B := (affine_isReduced_iff B).mp inferInstance
  let : _root_.IsReduced (A ⊗[K] B) := isReduced_tensorProduct_of_finiteType
  let e := pullback.congrHom hf.symm hg.symm ≪≫ pullbackSpecIso K A B
  exact isReduced_of_isOpenImmersion e.hom

/-- The relative product of two reduced schemes over an algebraically
closed field is reduced when one factor is locally of finite type. -/
theorem isReduced_pullback_of_locallyOfFiniteType {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [IsReduced X] [IsReduced Y] [LocallyOfFiniteType f] : IsReduced (pullback f g) := by
  let 𝒰 := X.affineOpenCover
  let 𝒱 := Y.affineOpenCover
  let 𝒲 := Scheme.Pullback.openCoverOfLeftRight 𝒰.openCover 𝒱.openCover f g
  apply (IsReduced.iff_of_openCover _ 𝒲).mpr
  rintro ⟨i, j⟩
  let : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  let : IsOpenImmersion (𝒱.f j) := 𝒱.map_prop j
  let hA : IsReduced (Spec (𝒰.X i)) := isReduced_of_isOpenImmersion (𝒰.f i)
  let hB : IsReduced (Spec (𝒱.X j)) := isReduced_of_isOpenImmersion (𝒱.f j)
  change IsReduced (pullback (𝒰.f i ≫ f) (𝒱.f j ≫ g))
  exact isReduced_affinePullback (𝒰.f i ≫ f) (𝒱.f j ≫ g)

end QtSelection.Geometry
