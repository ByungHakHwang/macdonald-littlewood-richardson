import QtSelection.Geometry.Canonical.ClosedImmersionStalkTopDual

/-!
# Independence of frames in the closed immersion top stalk dual
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex HomologicalComplex
open RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u v

/-- Two linear coordinate frames of a line differ by a unit. Their unit
vectors differ by the inverse unit. -/
theorem exists_unit_rescale_linearFrames {R : Type u} [CommRing R]
    {L : Type v} [AddCommGroup L] [Module R L] (p p' : L ≃ₗ[R] R) :
    ∃ a : Rˣ, (∀ z, p' z = (a : R) * p z) ∧ p'.symm 1 = (↑a⁻¹ : R) • p.symm 1 := by
  let e := p.symm.trans p'
  have he (r : R) : e r = r * e 1 := by
    simpa only [smul_eq_mul, mul_one] using e.map_smul r (1 : R)
  have hi : e.symm 1 * e 1 = 1 := (he (e.symm 1)).symm.trans (e.apply_symm_apply 1)
  let a : Rˣ := ⟨e 1, e.symm 1, (mul_comm _ _).trans hi, hi⟩
  have hp (z : L) : p' z = (a : R) * p z := by
    calc
      p' z = e (p z) := (congrArg p' (p.symm_apply_apply z)).symm
      _ = p z * e 1 := he (p z)
      _ = (a : R) * p z := mul_comm _ _
  refine ⟨a, hp, p'.injective ?_⟩
  rw [p'.apply_symm_apply, map_smul, hp, p.apply_symm_apply, mul_one, smul_eq_mul, Units.inv_mul]

set_option quotPrecheck false
set_option maxRecDepth 4000

set_option hygiene false
local notation "x" => i y
local notation "Rstalk" => Y.presheaf.stalk (i y)
local notation "Bstalk" => X.presheaf.stalk y
local notation "I" => RingHom.ker (i.stalkMap y).hom
local notation "Xpush" => Scheme.Modules.pushforward i
local notation "F" => schemeModuleStalkFunctor Y x
local notation "F₁" => Functor.mapHomologicalComplex (F) (ComplexShape.up ℤ)
local notation "α" => affineBaseStalkAlgebra κ f x
local notation "β" => affineBaseStalkAlgebra κ (i ≫ f) y
set_option hygiene true

variable (κ : Type u) [CommRing κ] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (f : Y ⟶ Spec (CommRingCat.of κ)) (y : X)

local instance closedImmersionStalkTopDualIndependenceQuotientAlgebra :
    Algebra Rstalk Bstalk := (i.stalkMap y).hom.toAlgebra

/-- The normalized top stalk comparison is independent of the regular
equations, bases, and splittings inducing the same conormal sequence.
Ambient frame coordinates may vary when the coefficient map sends their
unit vectors to the corresponding unit vectors of the determinant. -/
theorem closedImmersionStalkTopDualEquiv_independent
    (M : X.Modules) (N : Y.Modules) (K : CochainComplex Y.Modules ℤ) (d : ℤ)
    (e₀ : K.homology 0 ≅ (Xpush).obj M)
    [CochainComplex.IsStrictlyLE ((F₁).obj K) d]
    [CochainComplex.IsGE ((F₁).obj K) 0] [CochainComplex.IsLE ((F₁).obj K) 0]
    [∀ z : ℤ, Projective (schemeModuleStalk (K.X z) x)]
    {k s : ℕ} {ι ι' : Type u} [Fintype ι] [Fintype ι']
    (a a' : Fin (k + 1) → Rstalk)
    (hGen : Ideal.ofList (List.ofFn a) = I) (hGen' : Ideal.ofList (List.ofFn a') = I)
    (hReg : IsWeaklyRegular Rstalk (List.ofFn a)) (hReg' : IsWeaklyRegular Rstalk (List.ofFn a'))
    (b : Module.Basis ι Bstalk (schemeModuleStalk M y))
    (b' : Module.Basis ι' Bstalk (schemeModuleStalk M y))
    (v v' : schemeModuleStalk N x ≃ₗ[Rstalk] Rstalk)
    (hEval : ∀ z : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X z) N x))
    (hTarget : Function.Bijective (schemeModuleInternalHomStalkEval M
      (relativeExteriorCotangentSheaf κ (i ≫ f) s) y)) :
    letI : Algebra κ Rstalk := α
    letI : Algebra κ Bstalk := β
    let T := Bstalk ⊗[Rstalk] (KaehlerDifferential κ Rstalk)
    let Q := KaehlerDifferential κ Bstalk
    let D := ⋀[Bstalk]^(k + 1 + s) T
    letI : Module Rstalk D := Module.compHom _ (i.stalkMap y).hom
    ∀ (w w' : D ≃ₗ[Bstalk] Bstalk) (c c' : Module.Basis (Fin s) Bstalk Q)
      (e e' : T ≃ₗ[Bstalk] (Bstalk ⊗[Rstalk] I) × Q)
      (eω : schemeModuleStalk (relativeExteriorCotangentSheaf κ (i ≫ f) s) y ≃ₗ[Bstalk] ⋀[Bstalk]^s Q)
      (j : schemeModuleStalk N x →ₗ[Rstalk] D),
      (∀ z, e.symm (z, 0) = e'.symm (z, 0)) → (∀ z, (e z).2 = (e' z).2) →
      j (v.symm 1) = w.symm 1 → j (v'.symm 1) = w'.symm 1 →
      closedImmersionStalkTopDualEquiv κ i f y M N K d e₀ a hGen hReg b v hEval hTarget w c e eω =
        closedImmersionStalkTopDualEquiv κ i f y M N K d e₀ a' hGen' hReg' b' v' hEval hTarget w' c' e' eω := by
  let _ : Algebra κ Rstalk := α
  let _ : Algebra κ Bstalk := β
  intro _ _ D
  let _ : Module Rstalk D := Module.compHom _ (i.stalkMap y).hom
  let _ : IsScalarTower Rstalk Bstalk D := IsScalarTower.of_compHom _ _ _
  let _ : Module Rstalk (schemeModuleStalk M y) := Module.compHom _ (i.stalkMap y).hom
  let _ : IsScalarTower Rstalk Bstalk (schemeModuleStalk M y) := IsScalarTower.of_compHom _ _ _
  intro w w' c c' e e' eω j hi hp hw hw'
  obtain ⟨u, hu, huInv⟩ := exists_unit_rescale_linearFrames v v'
  have hwInv : w'.symm 1 = algebraMap Rstalk Bstalk (↑u⁻¹ : Rstalk) • w.symm 1 := by
    calc
      w'.symm 1 = j (v'.symm 1) := hw'.symm
      _ = j ((↑u⁻¹ : Rstalk) • v.symm 1) := congrArg j huInv
      _ = (↑u⁻¹ : Rstalk) • j (v.symm 1) := j.map_smul _ _
      _ = algebraMap Rstalk Bstalk (↑u⁻¹ : Rstalk) • w.symm 1 :=
        (IsScalarTower.algebraMap_smul Bstalk _ _).symm.trans
          (congrArg (fun z : D ↦ algebraMap Rstalk Bstalk (↑u⁻¹ : Rstalk) • z) hw)
  let P := (Xpush).obj M
  let EF := (linearExtFunctor Rstalk (ModuleCat.{u} Rstalk) (k + 1)).flip.obj (ModuleCat.of Rstalk Rstalk)
  let q := closedImmersionModulePushforwardStalkIso i M y
  let p := (EF.mapIso q.symm.op).toLinearEquiv
  let eTarget := closedImmersionStalkTopDualTargetEquiv κ i f y M s hTarget eω
  let hS := i.stalkMap_surjective y
  apply LinearEquiv.ext
  intro z
  let ξ := (schemeModuleNativeStalkExtFromResolutionEquiv x K P N d e₀ v hEval (k + 1)).symm z
  let ξ' := (schemeModuleNativeStalkExtFromResolutionEquiv x K P N d e₀ v' hEval (k + 1)).symm z
  have hξ : p ξ' = (u : Rstalk) • p ξ := by
    exact (congrArg p (schemeModuleNativeStalkExtFromResolutionEquiv_symm_rescale
      x K P N d e₀ v v' hEval (u : Rstalk) hu (k + 1) z)).trans (p.map_smul _ _)
  change eTarget.symm (extFiniteFreeRegularCotangentEquiv a hGen hS hReg b w c e (p ξ)) =
    eTarget.symm (extFiniteFreeRegularCotangentEquiv a' hGen' hS hReg' b' w' c' e' (p ξ'))
  apply congrArg eTarget.symm
  let unscaled := extFiniteFreeRegularCotangentEquiv a' hGen' hS hReg' b' w c' e'
  let scaled := extFiniteFreeRegularCotangentEquiv a' hGen' hS hReg' b' w' c' e'
  calc
    extFiniteFreeRegularCotangentEquiv a hGen hS hReg b w c e (p ξ) = unscaled (p ξ) :=
      congrArg (fun g ↦ g (p ξ))
        (extFiniteFreeRegularCotangentEquiv_independent a hGen hS hReg b a' hGen' hReg' b' w c c' e e' hi hp)
    _ = scaled ((u : Rstalk) • p ξ) :=
      (extFiniteFreeRegularCotangentEquiv_frame a' hGen' hS hReg' b' w w' c' e' u hwInv (p ξ)).symm
    _ = scaled (p ξ') := congrArg scaled hξ.symm

end QtSelection.Geometry.Canonical
