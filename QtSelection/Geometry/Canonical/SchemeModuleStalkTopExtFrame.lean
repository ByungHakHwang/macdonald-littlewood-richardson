import QtSelection.Geometry.Canonical.SchemeModuleNativeStalkExtNormalization
import QtSelection.Geometry.Canonical.SchemeModuleStalkTopExtCotangent
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Cancellation of frame changes in the literal stalk Ext comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex
open CochainComplex.HomComplex HomologicalComplex QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

private theorem cochainHomologyMap_smul {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) (r : R) (n : ℤ) :
    homologyMap (r • f) n = r • homologyMap f n := by
  let F := shortComplexFunctor (ModuleCat.{u} R) (.up ℤ) n
  have h : F.map (r • f) = r • F.map f := ShortComplex.hom_ext _ _ rfl rfl rfl
  change ShortComplex.homologyMap (F.map (r • f)) = r • ShortComplex.homologyMap (F.map f)
  rw [h, ShortComplex.homologyMap_smul]

section Stalk

variable {X : Scheme.{u}} (x : X)

local notation "R" => X.presheaf.stalk x
local notation "F" => schemeModuleStalkFunctor X x
local notation "G" => Functor.mapHomologicalComplex (F) (ComplexShape.up ℤ)

private theorem schemeModuleStalkReflectedDualIso_hom_rescale (K : CochainComplex X.Modules ℤ) (N : X.Modules)
    (v v' : schemeModuleStalk N x ≃ₗ[R] R)
    (hEval : ∀ i : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x))
    (r : R) (hv : ∀ z, v' z = r * v z) :
    (schemeModuleStalkReflectedDualIso x K N v' hEval).hom =
      r • (schemeModuleStalkReflectedDualIso x K N v hEval).hom := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro m
  change v' (schemeModuleInternalHomStalkEval (K.X (-i)) N x f m) =
    r * v (schemeModuleInternalHomStalkEval (K.X (-i)) N x f m)
  exact hv _

/-- The normalized inverse native stalk comparison scales by the
ambient frame coefficient. -/
theorem schemeModuleNativeStalkExtFromResolutionEquiv_symm_rescale
    (K : CochainComplex X.Modules ℤ) (A N : X.Modules) (d : ℤ) (e : K.homology 0 ≅ A)
    [CochainComplex.IsStrictlyLE ((G).obj K) d]
    [CochainComplex.IsGE ((G).obj K) 0] [CochainComplex.IsLE ((G).obj K) 0]
    [∀ i : ℤ, Projective (schemeModuleStalk (K.X i) x)]
    (v v' : schemeModuleStalk N x ≃ₗ[R] R)
    (hEval : ∀ i : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x))
    (r : R) (hv : ∀ z, v' z = r * v z) (n : ℕ)
    (z : schemeModuleStalk ((schemeModuleReflectedInternalHom K N).homology n) x) :
    (schemeModuleNativeStalkExtFromResolutionEquiv x K A N d e v' hEval n).symm z =
      r • (schemeModuleNativeStalkExtFromResolutionEquiv x K A N d e v hEval n).symm z := by
  let Kₓ := (G).obj K
  let _ (i : ℤ) : Projective (Kₓ.X i) := inferInstanceAs (Projective (schemeModuleStalk (K.X i) x))
  let L := schemeModuleReflectedInternalHom K N
  let ρ := (extLinearEquivOfBoundedReflectedDual Kₓ d (schemeModuleStalk A x) n
    ((K.sc 0).mapHomologyIso (F) ≪≫ (F).mapIso e)).symm
  let t := schemeModuleStalkReflectedDualIso x K N v hEval
  let t' := schemeModuleStalkReflectedDualIso x K N v' hEval
  let z₀ := ((L.sc n).mapHomologyIso (F)).inv z
  have h : t'.hom = r • t.hom := schemeModuleStalkReflectedDualIso_hom_rescale x K N v v' hEval r hv
  have hH := congrArg (fun f ↦ f z₀) (cochainHomologyMap_smul t.hom r n)
  change homologyMap (r • t.hom) n z₀ = r • homologyMap t.hom n z₀ at hH
  change ρ (homologyMap t'.hom n z₀) = r • ρ (homologyMap t.hom n z₀)
  rw [h, hH, map_smul]

end Stalk

section Adjunction

open RingTheory.Sequence

set_option quotPrecheck false
set_option hygiene false
local notation "AmbientDet" => (⋀[S]^(k + 1 + s) T)
local notation "C" => S ⊗[R] RingHom.ker (algebraMap R S)
set_option hygiene true

variable {R S E T Q ι : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E]
  [AddCommGroup T] [Module S T] [AddCommGroup Q] [Module S Q] [Fintype ι]
  {k s : ℕ}

/-- Cotangent adjunction cancels the Ext-coordinate scalar against the
inverse scalar on the ambient frame. -/
theorem extFiniteFreeRegularCotangentEquiv_frame
    (a : Fin (k + 1) → R) (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
    (hS : Function.Surjective (algebraMap R S)) (hReg : IsWeaklyRegular R (List.ofFn a))
    (b : Module.Basis ι S E) (w w' : AmbientDet ≃ₗ[S] S)
    (c : Module.Basis (Fin s) S Q) (e : T ≃ₗ[S] C × Q)
    (u₀ : Rˣ) (hw : w'.symm 1 = algebraMap R S (↑u₀⁻¹ : R) • w.symm 1)
    (ξ : Ext (ModuleCat.of R E) (ModuleCat.of R R) (k + 1)) :
    extFiniteFreeRegularCotangentEquiv a hGen hS hReg b w' c e ((u₀ : R) • ξ) =
      extFiniteFreeRegularCotangentEquiv a hGen hS hReg b w c e ξ := by
  let q := extFiniteFreeRegularQuotientTopEquiv a hGen hS hReg b
  let adj := splitCotangentAdjunction (regularQuotientConormalBasis a hGen hReg) c e
  let u₁ : Sˣ := Units.map (algebraMap R S).toMonoidHom u₀
  have h : q ((u₀ : R) • ξ) = (u₁ : S) • q ξ :=
    (q.map_smul _ _).trans (IsScalarTower.algebraMap_smul S (u₀ : R) (q ξ)).symm
  change cotangentAdjunctionHomEquiv w' adj (q ((u₀ : R) • ξ)) =
    cotangentAdjunctionHomEquiv w adj (q ξ)
  rw [h]
  exact cotangentAdjunctionHomEquiv_frame w adj w' u₁ hw _

end Adjunction

end QtSelection.Geometry.Canonical
