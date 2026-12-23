import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenCohomology
import QtSelection.Geometry.Canonical.SchemeModuleAffineInternalHomSections
import QtSelection.Geometry.Canonical.SchemeModuleNativeStalkExtNormalization

/-!
# Affine open section duals and native ambient stalk duals
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CochainComplex HomologicalComplex
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "c" => ComplexShape.up ℤ

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

local notation "SecRing" => Γ(X, U)
local notation "G" => schemeModuleSectionsOnOpen U
local notation "G₁" => Functor.mapHomologicalComplex (G) c

/-- The native affine sections of a reflected internal Hom are the
reflected linear dual in the chosen affine frame. -/
def schemeModuleAffineOpenReflectedDualIso (K : CochainComplex X.Modules ℤ)
    (N : X.Modules) (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent) (v : Γ(N, U) ≃ₗ[SecRing] SecRing) :
    (G₁).obj (schemeModuleReflectedInternalHom K N) ≅ cochainLinearDual ((G₁).obj K) := by
  let L := schemeModuleReflectedInternalHom K N
  let K₀ : CochainComplex (ModuleCat.{u} SecRing) ℤ := (G₁).obj K
  let L₀ : CochainComplex (ModuleCat.{u} SecRing) ℤ := (G₁).obj L
  let p (i : ℤ) : L₀.X i ≃ₗ[SecRing] Module.Dual SecRing (K₀.X (-i)) :=
    let _ : (K.X (-i)).IsQuasicoherent := hK (-i)
    (schemeModuleAffineInternalHomSectionsEquiv (K.X (-i)) N hU).trans (LinearEquiv.congrRight v)
  refine cochainLinearDualIso_of_adjoint K₀ L₀ p ?_
  intro i z
  apply LinearMap.ext
  intro m
  change v (schemeModuleInternalHomSectionEval (K.X (-(i + 1))) N U
    ((L.d i (i + 1)).app U z) m) =
    v (schemeModuleInternalHomSectionEval (K.X (-i)) N U z ((K.d (-(i + 1)) (-i)).app U m))
  rw [schemeModuleReflectedInternalHom_d]
  exact congrArg v (LinearMap.congr_fun
    (schemeModuleInternalHomSectionEval_precomp (N := N) (K.d (-(i + 1)) (-i)) U z) m)

variable (y : PrimeSpectrum Γ(X, U))

local notation "x" => hU.fromSpec y
local notation "StalkRing" => X.presheaf.stalk (hU.fromSpec y)
local instance affineOpenDualStalkAlgebra : Algebra SecRing StalkRing := schemeModuleAffineOpenStalkAlgebra hU y
local notation "E" => ModuleCat.extendScalars (algebraMap SecRing StalkRing)
local notation "E₁" => Functor.mapHomologicalComplex (E) c

/-- Extend the affine section frame to the native ambient stalk. -/
def schemeModuleAffineOpenStalkFrame (N : X.Modules) [N.IsQuasicoherent]
    (v : Γ(N, U) ≃ₗ[SecRing] SecRing) : schemeModuleStalk N x ≃ₗ[StalkRing] StalkRing :=
  (schemeModuleAffineOpenStalkIso hU y N).toLinearEquiv.symm.trans
    (((E).mapIso v.toModuleIso).toLinearEquiv.trans
      (TensorProduct.AlgebraTensorModule.rid SecRing StalkRing StalkRing))

theorem schemeModuleAffineOpenStalkFrame_tmul (N : X.Modules) [N.IsQuasicoherent]
    (v : Γ(N, U) ≃ₗ[SecRing] SecRing) (r : StalkRing) (m : Γ(N, U)) :
    schemeModuleAffineOpenStalkFrame hU y N v
      ((schemeModuleAffineOpenStalkIso hU y N).hom (r ⊗ₜ[SecRing] m)) = r * algebraMap SecRing StalkRing (v m) := by
  let e := (schemeModuleAffineOpenStalkIso hU y N).toLinearEquiv
  change (TensorProduct.AlgebraTensorModule.rid SecRing StalkRing StalkRing)
    (((E).mapIso v.toModuleIso).hom (e.symm (e (r ⊗ₜ[SecRing] m)))) = _
  rw [e.symm_apply_apply]
  change (TensorProduct.AlgebraTensorModule.rid SecRing StalkRing StalkRing) (r ⊗ₜ[SecRing] v m) = _
  simp [Algebra.smul_def, mul_comm]

private theorem schemeModuleAffineOpenInternalHomStalkEval_tmul (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] [(schemeModuleInternalHom M N).IsQuasicoherent]
    (r s : StalkRing) (φ : Γ(schemeModuleInternalHom M N, U)) (m : Γ(M, U)) :
    schemeModuleInternalHomStalkEval M N x
      ((schemeModuleAffineOpenStalkIso hU y (schemeModuleInternalHom M N)).hom (r ⊗ₜ[SecRing] φ))
      ((schemeModuleAffineOpenStalkIso hU y M).hom (s ⊗ₜ[SecRing] m)) =
    (schemeModuleAffineOpenStalkIso hU y N).hom
      ((r * s) ⊗ₜ[SecRing] schemeModuleInternalHomSectionEval M N U φ m) := by
  let H := schemeModuleInternalHom M N
  let hx := schemeModuleAffineOpenStalkPointMem hU y
  let a := schemeModuleStalkGerm H x U hx φ
  let b := schemeModuleStalkGerm M x U hx m
  let z := schemeModuleInternalHomSectionEval M N U φ m
  have hφ := schemeModuleAffineOpenStalkComparison_tmul hU y H r φ
  have hm := schemeModuleAffineOpenStalkComparison_tmul hU y M s m
  have hn := schemeModuleAffineOpenStalkComparison_tmul hU y N (r * s) z
  calc
    _ = schemeModuleInternalHomStalkEval M N x (r • a) (s • b) :=
      congrArg₂ (fun φ m ↦ schemeModuleInternalHomStalkEval M N x φ m) hφ hm
    _ = (r * s) • schemeModuleStalkGerm N x U hx z := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm s r]
      exact congrArg ((r * s) • ·) (schemeModuleInternalHomStalkEval_germ x U hx φ m)
    _ = _ := hn.symm

/-- The transpose pairing on literal stalks is flat extension of the
transpose pairing on the affine section complexes. -/
theorem schemeModuleAffineOpenReflectedDualIso_stalk
    (K : CochainComplex X.Modules ℤ) (N : X.Modules) [N.IsQuasicoherent]
    (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent)
    (hL : ∀ i : ℤ, ((schemeModuleReflectedInternalHom K N).X i).IsQuasicoherent)
    [∀ i : ℤ, Module.Finite SecRing (((G₁).obj K).X i)]
    [∀ i : ℤ, Module.Projective SecRing (((G₁).obj K).X i)]
    (v : Γ(N, U) ≃ₗ[SecRing] SecRing)
    (hEval : ∀ i : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x)) :
    (schemeModuleAffineOpenStalkComplexIso hU y (schemeModuleReflectedInternalHom K N) hL).hom ≫
      (schemeModuleStalkReflectedDualIso x K N (schemeModuleAffineOpenStalkFrame hU y N v) hEval).hom =
    (E₁).map (schemeModuleAffineOpenReflectedDualIso hU K N hK v).hom ≫
      (cochainLinearDualExtendScalarsIso SecRing StalkRing ((G₁).obj K)).hom ≫
        cochainLinearDualMap (schemeModuleAffineOpenStalkComplexIso hU y K hK).inv := by
  apply HomologicalComplex.hom_ext
  intro i
  let M := K.X (-i)
  let H := schemeModuleInternalHom M N
  let _ : Module.Finite SecRing Γ(M, U) := inferInstanceAs (Module.Finite SecRing (((G₁).obj K).X (-i)))
  let _ : Module.Projective SecRing Γ(M, U) := inferInstanceAs (Module.Projective SecRing (((G₁).obj K).X (-i)))
  let _ : M.IsQuasicoherent := hK (-i)
  let _ : H.IsQuasicoherent := hL i
  let _ : Module SecRing (Module.Dual StalkRing (schemeModuleStalk M x)) := Module.compHom _ (algebraMap SecRing StalkRing)
  let _ : IsScalarTower SecRing StalkRing (Module.Dual StalkRing (schemeModuleStalk M x)) :=
    IsScalarTower.of_compHom SecRing StalkRing _
  apply ModuleCat.hom_ext
  apply TensorProduct.AlgebraTensorModule.ext (R := SecRing) (A := StalkRing) (M := StalkRing) (N := Γ(H, U))
    (P := Module.Dual StalkRing (schemeModuleStalk M x))
  intro r φ
  let u := (schemeModuleAffineOpenStalkIso hU y M).toLinearEquiv
  let f := ((schemeModuleAffineOpenStalkComplexIso hU y (schemeModuleReflectedInternalHom K N) hL).hom ≫
    (schemeModuleStalkReflectedDualIso x K N (schemeModuleAffineOpenStalkFrame hU y N v) hEval).hom).f i
  let g := ((E₁).map (schemeModuleAffineOpenReflectedDualIso hU K N hK v).hom ≫
    (cochainLinearDualExtendScalarsIso SecRing StalkRing ((G₁).obj K)).hom ≫
      cochainLinearDualMap (schemeModuleAffineOpenStalkComplexIso hU y K hK).inv).f i
  change f (r ⊗ₜ[SecRing] φ) = g (r ⊗ₜ[SecRing] φ)
  suffices h : (f (r ⊗ₜ[SecRing] φ)).comp u.toLinearMap = (g (r ⊗ₜ[SecRing] φ)).comp u.toLinearMap by
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := u.surjective z
    exact DFunLike.congr_fun h w
  apply TensorProduct.AlgebraTensorModule.ext (R := SecRing) (A := StalkRing) (M := StalkRing) (N := Γ(M, U))
    (P := StalkRing)
  intro s m
  let q := schemeModuleAffineInternalHomSectionsEquiv M N hU
  let M₀ : ModuleCat.{u} SecRing := (G).obj M
  let _ : Module.Finite SecRing M₀ := inferInstanceAs (Module.Finite SecRing (((G₁).obj K).X (-i)))
  let _ : Module.Projective SecRing M₀ := inferInstanceAs (Module.Projective SecRing (((G₁).obj K).X (-i)))
  have h := schemeModuleAffineOpenInternalHomStalkEval_tmul hU y M N r s φ m
  have h' := moduleDualExtendScalarsIso_hom_tmul_tmul SecRing StalkRing M₀
    r s ((LinearEquiv.congrRight v) (q φ)) m
  change schemeModuleAffineOpenStalkFrame hU y N v (schemeModuleInternalHomStalkEval M N x
    ((schemeModuleAffineOpenStalkIso hU y H).hom (r ⊗ₜ[SecRing] φ)) (u (s ⊗ₜ[SecRing] m))) =
    (moduleDualExtendScalarsIso SecRing StalkRing M₀).hom
      (r ⊗ₜ[SecRing] (LinearEquiv.congrRight v) (q φ)) (u.symm (u (s ⊗ₜ[SecRing] m)))
  rw [u.symm_apply_apply]
  exact (congrArg (schemeModuleAffineOpenStalkFrame hU y N v) h).trans
    ((schemeModuleAffineOpenStalkFrame_tmul hU y N v (r * s)
      (schemeModuleInternalHomSectionEval M N U φ m)).trans h'.symm)

end QtSelection.Geometry.Canonical
