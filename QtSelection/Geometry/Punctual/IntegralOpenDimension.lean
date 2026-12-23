import QtSelection.Geometry.Punctual.GenericDimension
import QtSelection.Geometry.Punctual.OpenCoverDimension
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Dimension of nonempty affine opens in an integral scheme

Every nonempty affine open has the scheme's function field as its fraction
field. Its dimension is therefore independent of the chosen affine open.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Punctual

universe u

private theorem exists_affineOpen_dimension (K : Type u) [Field K] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    ∃ d : ℕ, ∀ (U : X.Opens) (_ : IsAffineOpen U) [Nonempty U],
      topologicalKrullDim U = d := by
  let R := CommRingCat.of K
  let b := (Scheme.ΓSpecIso R).inv ≫ f.appTop
  let : Nonempty (⊤ : X.Opens) := ⟨⟨Nonempty.some inferInstance, trivial⟩⟩
  let : Algebra K X.functionField := (b ≫ X.germToFunctionField ⊤).hom.toAlgebra
  refine ⟨(Algebra.trdeg K X.functionField).toNat, fun U hU inst ↦ ?_⟩
  let r : Γ(X, ⊤) ⟶ Γ(X, U) := X.presheaf.map (homOfLE le_top).op
  let : Algebra K Γ(X, U) := (b ≫ r).hom.toAlgebra
  let : IsScalarTower K Γ(X, U) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    have hGerm : r ≫ X.germToFunctionField U = X.germToFunctionField ⊤ :=
      X.presheaf.germ_res (homOfLE le_top) (genericPoint X) _
    change (b ≫ X.germToFunctionField ⊤).hom = ((b ≫ r) ≫ X.germToFunctionField U).hom
    exact congrArg CommRingCat.Hom.hom
      ((congrArg (b ≫ ·) hGerm).symm.trans (Category.assoc _ _ _).symm)
  have hApp : f.appLE ⊤ U (show U ≤ f ⁻¹ᵁ ⊤ from by simp) = f.appTop ≫ r := by
    rfl
  let : Algebra.FiniteType K Γ(X, U) := by
    apply RingHom.finiteType_algebraMap.mp
    change (((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫ r).hom.FiniteType
    rw [Category.assoc, ← hApp]
    exact (f.finiteType_appLE (isAffineOpen_top _) hU _).comp
      (RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.surjective)
  let : IsFractionRing Γ(X, U) X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have h := hU.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _
  exact h.trans ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (ringKrullDim_eq_trdeg_fraction K Γ(X, U) X.functionField))

/-- The dimension of a nonempty affine open in an integral scheme locally of
finite type over a field equals the dimension of the whole scheme. -/
theorem topologicalKrullDim_spec_eq_of_isOpenImmersion
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    {A : CommRingCat.{u}} (c : Spec A ⟶ X) [IsOpenImmersion c] [Nontrivial A] :
    topologicalKrullDim (Spec A) = topologicalKrullDim X := by
  obtain ⟨d, hd⟩ := exists_affineOpen_dimension K f
  have aux {B : CommRingCat.{u}} (j : Spec B ⟶ X) [IsOpenImmersion j]
      [Nonempty (Spec B)] : topologicalKrullDim (Spec B) = d := by
    let : Nonempty j.opensRange := ⟨⟨j (Nonempty.some inferInstance), ⟨_, rfl⟩⟩⟩
    exact (j.isoOpensRange.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
      (hd _ (isAffineOpen_opensRange j))
  let : Nonempty (Spec A) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  have hC := aux c
  apply le_antisymm c.isOpenEmbedding.isInducing.topologicalKrullDim_le
  let 𝒰 := X.affineOpenCover
  let g (i : 𝒰.I₀) : Spec (𝒰.X i) → X := 𝒰.f i
  have hOpen (i : 𝒰.I₀) : Topology.IsOpenEmbedding (g i) := by
    let : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
    exact (𝒰.f i).isOpenEmbedding
  rw [topologicalKrullDim_eq_iSup_of_openCover g hOpen 𝒰.openCover.exists_eq, hC]
  refine iSup_le fun i ↦ ?_
  let : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  cases isEmpty_or_nonempty (Spec (𝒰.X i)) with
  | inl h =>
    let : IsEmpty (TopologicalSpace.IrreducibleCloseds (Spec (𝒰.X i))) :=
      ⟨fun z ↦ h.false z.isIrreducible.nonempty.some⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le
  | inr h => exact (aux (𝒰.f i)).le

/-- Every nonempty open subscheme of an integral scheme locally of finite type
over a field has the full dimension. -/
theorem topologicalKrullDim_eq_of_isOpenImmersion
    (K : Type u) [Field K] {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (c : Y ⟶ X) [IsOpenImmersion c] [Nonempty Y] :
    topologicalKrullDim Y = topologicalKrullDim X := by
  let y : Y := Nonempty.some inferInstance
  let 𝒰 := Y.affineOpenCover
  let i := 𝒰.idx y
  let : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  let : Nonempty (Spec (𝒰.X i)) := ⟨(𝒰.covers y).choose⟩
  let : Nontrivial (𝒰.X i) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨(𝒰.covers y).choose⟩
  have h := topologicalKrullDim_spec_eq_of_isOpenImmersion K f (𝒰.f i ≫ c)
  exact le_antisymm c.isOpenEmbedding.isInducing.topologicalKrullDim_le
    (h.symm.le.trans (𝒰.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le)

end QtSelection.Geometry.Punctual
