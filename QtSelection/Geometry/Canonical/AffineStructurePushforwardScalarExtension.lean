import QtSelection.Geometry.Canonical.AffineStructurePushforwardBaseChange
import QtSelection.Geometry.Cohomology.SchemeStructureGlobalSections

/-!
# Extension of affine direct image scalar equivariance
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u v w

set_option quotPrecheck false

/-- Linearity over the two coefficient factors extends across a surjective
map from their tensor product. -/
theorem linearMap_intertwines_of_surjective_tensor
    {R A S B : Type u} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    [Algebra R A] [Algebra R S] [Algebra S B]
    {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
    [Module S M] [Module S N] [Module B M] [Module B N]
    [IsScalarTower S B M] [IsScalarTower S B N]
    (f : M →ₗ[S] N) (l : A →+* B) (d : S ⊗[R] A →+* B) (hd : Function.Surjective d)
    (hMul : ∀ s a, d (s ⊗ₜ[R] a) = algebraMap S B s * l a)
    (hf : ∀ a x, f (l a • x) = l a • f x) (b : B) (x : M) : f (b • x) = b • f x := by
  obtain ⟨z, rfl⟩ := hd b
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    rw [hMul]
    simpa only [mul_smul, IsScalarTower.algebraMap_smul, LinearMap.map_smul] using
      congrArg (fun y : N ↦ s • y) (hf a x)
  | add a b ha hb => simp only [map_add, add_smul, ha, hb]

section AffineSquare

set_option hygiene false
local notation "S" => Γ(X', U)
local notation "B" => Γ(Y', q ⁻¹ᵁ U)
set_option hygiene true

variable {R : Type u} [CommRing R] {Y X' Y' : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of R)} {j : X' ⟶ Spec (CommRingCat.of R)}
  {q : Y' ⟶ X'} {g : Y' ⟶ Y} (H : IsPullback g q p j) [IsAffine Y]
  (U : X'.Opens) (hU : IsAffineOpen U)

local instance : Algebra S B := (q.app U).hom.toAlgebra

variable {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
  [Module Γ(X', U) M] [Module Γ(X', U) N]
  [Module Γ(Y', q ⁻¹ᵁ U) M] [Module Γ(Y', q ⁻¹ᵁ U) N]
  [IsScalarTower Γ(X', U) Γ(Y', q ⁻¹ᵁ U) M] [IsScalarTower Γ(X', U) Γ(Y', q ⁻¹ᵁ U) N]

include H hU

end AffineSquare

section AffineOpenSquare

variable {X Y X' Y' : Scheme.{u}} {p : Y ⟶ X} {j : X' ⟶ X}
  {q : Y' ⟶ X'} {g : Y' ⟶ Y} (H : IsPullback g q p j) [IsAffineHom p]
  (U : X.Opens) (hU : IsAffineOpen U) (hU' : IsAffineOpen (j ⁻¹ᵁ U))

local notation "W" => j ⁻¹ᵁ U
local notation "V" => p ⁻¹ᵁ U
local notation "V'" => q ⁻¹ᵁ (W)
local notation "S" => Γ(X', W)
local notation "A" => Γ(Y, V)
local notation "B" => Γ(Y', V')
local notation "C" => Γ(X, U)

local instance : Algebra S B := (q.app W).hom.toAlgebra

variable {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
  [Module Γ(X', j ⁻¹ᵁ U) M] [Module Γ(X', j ⁻¹ᵁ U) N]
  [Module Γ(Y', q ⁻¹ᵁ (j ⁻¹ᵁ U)) M] [Module Γ(Y', q ⁻¹ᵁ (j ⁻¹ᵁ U)) N]
  [IsScalarTower Γ(X', j ⁻¹ᵁ U) Γ(Y', q ⁻¹ᵁ (j ⁻¹ᵁ U)) M]
  [IsScalarTower Γ(X', j ⁻¹ᵁ U) Γ(Y', q ⁻¹ᵁ (j ⁻¹ᵁ U)) N]

include hU hU'

/-- A base-linear comparison on an actual affine pullback chart is linear
for all ordered-source coefficients if it is linear for the old ones. -/
theorem structurePushforwardSectionBaseChange_intertwines (f : M →ₗ[S] N)
    (hf : ∀ (b : A) (x : M),
      f (g.appLE V V' (by
        change (q ≫ j) ⁻¹ᵁ U ≤ (g ≫ p) ⁻¹ᵁ U
        rw [H.w]) b • x) =
        g.appLE V V' (by
          change (q ≫ j) ⁻¹ᵁ U ≤ (g ≫ p) ⁻¹ᵁ U
          rw [H.w]) b • f x)
    (b : B) (x : M) : f (b • x) = b • f x := by
  let : Algebra C S := (j.app U).hom.toAlgebra
  let : Algebra C A := (p.app U).hom.toAlgebra
  let hEq : V' = g ⁻¹ᵁ V := congrArg (fun a : Y' ⟶ X ↦ a ⁻¹ᵁ U) H.w.symm
  let h : V' = g ⁻¹ᵁ V ⊓ q ⁻¹ᵁ (W) := by rw [← hEq, inf_idem]
  let l : Γ(Y, V) ⟶ Γ(Y', V') := g.appLE V V' hEq.le
  have hs := (isIso_pushoutSection_iff H (show W ≤ j ⁻¹ᵁ U from le_rfl)
    (show V ≤ p ⁻¹ᵁ U from le_rfl) h).mp
      (isIso_pushoutSection_of_isAffineOpen H le_rfl le_rfl h hU hU' (hU.preimage p))
  have hP : IsPushout (j.app U) (p.app U) (q.app W) l := by
    simpa only [Scheme.Hom.appLE_eq_app, l] using hs.flip
  let k := CommRingCat.isPushout_tensorProduct C S A
  let e := k.isoIsPushout _ _ hP
  let d := e.commRingCatIsoToRingEquiv
  have hMul (s : S) (a : A) : d (s ⊗ₜ[C] a) = (algebraMap S B) s * l a := by
    have hL : d (s ⊗ₜ[C] (1 : A)) = q.app W s :=
      congrArg (fun m : Γ(X', W) ⟶ Γ(Y', V') ↦ m s) (k.inl_isoIsPushout_hom _ _ hP)
    have hR : d ((1 : S) ⊗ₜ[C] a) = l a :=
      congrArg (fun m : Γ(Y, V) ⟶ Γ(Y', V') ↦ m a) (k.inr_isoIsPushout_hom _ _ hP)
    rw [show s ⊗ₜ[C] a = (s ⊗ₜ[C] (1 : A)) * ((1 : S) ⊗ₜ[C] a) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul, hL, hR]
    rfl
  exact linearMap_intertwines_of_surjective_tensor f l.hom d.toRingHom d.surjective hMul hf b x

end AffineOpenSquare

end QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Cohomology

universe u

variable {X Y : Scheme.{u}} (q : Y ⟶ X) (M : Y.Modules)

/-- The pushforward of multiplication by a global source function acts
on a section by its restriction to the corresponding source open. -/
theorem schemeModuleGlobalScalar_pushforward_app (a : Γ(Y, ⊤)) (U : X.Opens)
    (x : Γ((Scheme.Modules.pushforward q).obj M, U)) :
    ((Scheme.Modules.pushforward q).map (schemeModuleGlobalScalar M a)).app U x =
      Y.presheaf.map (q ⁻¹ᵁ U).leTop.op a • (show Γ(M, q ⁻¹ᵁ U) from x) :=
  schemeModuleGlobalScalar_app M a (q ⁻¹ᵁ U) x

end QtSelection.Geometry.Cohomology
