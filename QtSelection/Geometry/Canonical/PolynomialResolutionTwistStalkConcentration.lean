import QtSelection.Geometry.Canonical.PolynomialResolutionTwistQuasicoherence
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistAffineFrames
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomStalkTransport
import QtSelection.Geometry.Canonical.SchemeModuleStalkExtConcentration

-- This module meets the abelian structure of modules elaborated before
-- `projectiveModulesAbelian`, so it keeps that structure.
attribute [-instance] QtSelection.Geometry.Canonical.ProjectiveSpace.projectiveModulesAbelian

/-!
# Stalk concentration of the actual canonical dual of a twist resolution
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Abelian
open CategoryTheory.Limits Opposite CochainComplex
open QtSelection.Algebra

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra


variable {R : Type u} [CommRing R] {m lower len : ℕ}
  {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
  (P : FiniteGradedFreeResolution M len)

local notation "Z" => projectiveSpace R (m + 1)
local notation "U" => twistingCover R (m + 1)
local notation "W" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R (m + 1)) (m + 1)
local notation "C" => polynomialResolutionTwistCochainComplex P
local notation "D" => polynomialResolutionTwistDualComplex P

private theorem polynomialResolutionTwistCochainSectionModule_finiteFree
    (p : ℤ) (i : ULift.{u} (Fin (m + 1 + 1))) :
    Module.Finite Γ(Z, U i) Γ((C).X p, U i) ∧ Module.Free Γ(Z, U i) Γ((C).X p, U i) := by
  let S := Γ(Z, U i)
  let F := SheafOfModules.evaluation (Z).ringCatSheaf (op (U i))
  by_cases hp : p ≤ 0
  · let n := (-p).toNat
    have hn : -(n : ℤ) = p := by dsimp [n]; omega
    let e₀ : Γ((C).X p, U i) ≃ₗ[Γ(Z, U i)] Γ(polynomialResolutionTwistTerm P n, U i) :=
      (F.mapIso (polynomialResolutionTwistCochainTermIso P hn)).toLinearEquiv
    let e := e₀.trans (projectiveTwistBiproductAffineSectionEquiv R m (P.homogeneousBasis n).degree i)
    exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩
  · let : F.PreservesZeroMorphisms := ⟨fun _ _ ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      rfl⟩
    have h := F.map_isZero ((C).isZero_of_isStrictlyLE 0 p (by omega))
    let : Subsingleton Γ((C).X p, U i) := ModuleCat.subsingleton_of_isZero h
    let e : (Fin 0 → S) ≃ₗ[S] Γ((C).X p, U i) := LinearEquiv.ofSubsingleton _ _
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩

/-- The native twist resolution has projective literal stalks in every
integral cochain degree. -/
theorem polynomialResolutionTwistCochainStalk_projective (x : Z) (p : ℤ) :
    Projective (schemeModuleStalk ((C).X p) x) := by
  obtain ⟨i, y, rfl⟩ := exists_preimage_twistingCoverChart R m x
  let hU := isAffineOpen_twistingCoverChart R m i
  let : ((C).X p).IsQuasicoherent := polynomialResolutionTwistCochainTerm_isQuasicoherent P p
  let : Module.Free Γ(Z, U i) Γ((C).X p, U i) :=
    (polynomialResolutionTwistCochainSectionModule_finiteFree P p i).2
  exact schemeModuleStalkProjective_of_affineFree hU.fromSpec (ModuleCat.of Γ(Z, U i) Γ((C).X p, U i))
    (quasicoherentRestrictFromSpecIsoTildeSections ((C).X p) hU) y

/-- The canonical twist has a line frame over every native projective stalk. -/
def projectiveCanonicalLineStalkEquiv (x : Z) :
    schemeModuleStalk (W) x ≃ₗ[(Z).presheaf.stalk x] (Z).presheaf.stalk x := by
  let h := exists_preimage_twistingCoverChart R m x
  let i := Classical.choose h
  let y := Classical.choose (Classical.choose_spec h)
  have hy : (isAffineOpen_twistingCoverChart R m i).fromSpec y = x :=
    Classical.choose_spec (Classical.choose_spec h)
  rw [← hy]
  exact schemeModuleStalkLineEquiv_of_affineTrivial (isAffineOpen_twistingCoverChart R m i).fromSpec
    (projectiveCanonicalLineAffineFrame R m i) y

/-- Native internal Hom into the canonical line specializes to actual linear
maps on stalks in each degree of the twist resolution. -/
theorem polynomialResolutionTwistCochainStalkEval_bijective (x : Z) (p : ℤ) :
    Function.Bijective (schemeModuleInternalHomStalkEval ((C).X p) (W) x) := by
  obtain ⟨i, y, rfl⟩ := exists_preimage_twistingCoverChart R m x
  let hU := isAffineOpen_twistingCoverChart R m i
  let : ((C).X p).IsQuasicoherent := polynomialResolutionTwistCochainTerm_isQuasicoherent P p
  let h := polynomialResolutionTwistCochainSectionModule_finiteFree P p i
  let : Module.Finite Γ(Z, U i) Γ((C).X p, U i) := h.1
  let : Module.Free Γ(Z, U i) Γ((C).X p, U i) := h.2
  exact schemeModuleInternalHomStalkEval_bijective_of_affineFree hU.fromSpec
    (ModuleCat.of Γ(Z, U i) Γ((C).X p, U i)) (ModuleCat.of Γ(Z, U i) Γ(Z, U i))
    (quasicoherentRestrictFromSpecIsoTildeSections ((C).X p) hU)
    (projectiveCanonicalLineAffineFrame R m i) y

/-- Off-degree Ext vanishing of the augmentation stalks implies that the
actual canonical dual complex is cohomologically concentrated. -/
theorem polynomialResolutionTwistDualComplex_concentrated (A : (Z).Modules)
    (g : (C) ⟶ (CochainComplex.singleFunctor (Z).Modules 0).obj A) [QuasiIso g] (q : ℕ)
    (hExt : ∀ (x : Z) (n : ℕ), n ≠ q → ¬ IsZero (schemeModuleStalk A x) →
      Subsingleton (Ext (schemeModuleStalk A x) (ModuleCat.of ((Z).presheaf.stalk x) ((Z).presheaf.stalk x)) n)) :
    (D).IsGE q ∧ (D).IsLE q :=
  schemeModuleReflectedInternalHom_concentrated (C) A (W) g
    (polynomialResolutionTwistCochainStalk_projective P) (projectiveCanonicalLineStalkEquiv (R := R) (m := m))
    (polynomialResolutionTwistCochainStalkEval_bijective P) q hExt

end QtSelection.Geometry.Canonical.ProjectiveSpace
