import QtSelection.Geometry.Canonical.SchemeModulePreimmersionAffineBasis
import QtSelection.Geometry.Canonical.AffinePushforwardTwistedDualSections
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedLocalizedScalarExtension

/-!
# Equivariance of the twisted dual for localized ordered coefficients
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Cohomology

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

set_option hygiene false
local notation "Z" => orderedNestedFirstScheme K k
local notation "P" => Scheme.Modules.pushforward q
local notation "F" => (P).obj (structureModule Y')
local notation "D" => schemeModuleInternalHom (F) (structureModule X')
local notation "M" => schemeModuleTensor (D) W
local notation "act" r => (P).map (schemeModuleGlobalScalar (structureModule Y') r)
local notation "dual" r => schemeModuleTwistedDualPrecomp W (act r)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  {X' Y' : Scheme.{u}} {j : X' ⟶ nestedHilbertScheme K (k + 1) ((k + 1) + 1)}
  {q : Y' ⟶ X'} {g : Y' ⟶ orderedNestedFirstScheme K k}
  (H : IsPullback g q (orderedNestedFirstToNested K k) j)
  [IsAffineHom j] [IsPreimmersion j]
  (W : X'.Modules)

variable [((Scheme.Modules.pushforward q).obj (structureModule Y')).IsQuasicoherent]
  [W.IsQuasicoherent]
  [(schemeModuleInternalHom ((Scheme.Modules.pushforward q).obj (structureModule Y'))
    (structureModule X')).IsQuasicoherent]

include H

/-- On a localized ordered incidence, commuting with inherited global ordered
functions suffices for a morphism from the twisted dual to the structure
direct image to commute with every localized global ordered function. -/
theorem orderedNestedLocalizedTwistedDualMap_scalar (e : M ⟶ F)
    (he : ∀ r : Γ(Z, ⊤), (dual (g.appTop r)) ≫ e = e ≫ (act (g.appTop r)))
    (r : Γ(Y', ⊤)) : (dual r) ≫ e = e ≫ (act r) := by
  apply schemeModule_hom_ext_of_preimmersionAffineOpens j
  intro U x
  let V := j ⁻¹ᵁ U.val
  let hV : IsAffineOpen V := U.prop.preimage j
  let R := Γ(X', V)
  let B := Γ(Y', q ⁻¹ᵁ V)
  let : Algebra R B := (q.app V).hom.toAlgebra
  let res (z : Γ(Y', ⊤)) : B := Y'.presheaf.map (q ⁻¹ᵁ V).leTop.op z
  let dst := affineStructurePushforwardSectionsEquiv q (U := V)
  let src := affineStructurePushforwardTwistedDualSectionsEquiv q W hV
  let L := affineAlgebraDual R B ⊗[R] Γ(W, V)
  let f : L →ₗ[R] B := dst.toLinearMap.comp ((e.val.app (op V)).hom.comp src.symm.toLinearMap)
  have hs (s : Γ(Y', ⊤)) (y : Γ(M, V)) : src ((dual s).app V y) = res s • src y :=
    affineStructurePushforwardTwistedDualSectionsEquiv_scalar q W hV s y
  have ht (s : Γ(Y', ⊤)) (y : Γ(F, V)) : dst ((act s).app V y) = res s • dst y :=
    schemeModuleGlobalScalar_pushforward_app q (structureModule Y') s V y
  have hf (z : Γ(Z, ⊤)) (y : L) :
      f (res (g.appTop z) • y) = res (g.appTop z) • f y := by
    let s := g.appTop z
    let y₀ := src.symm y
    have hsrc : src ((dual s).app V y₀) = res s • y := by
      exact (hs s y₀).trans (congrArg (fun w ↦ res s • w) (src.apply_symm_apply y))
    have hEq := congrArg (fun η : M ⟶ F ↦ η.app V y₀) (he z)
    have h : e.app V ((dual s).app V y₀) = (act s).app V (e.app V y₀) := hEq
    calc
      f (res s • y) = f (src ((dual s).app V y₀)) := congrArg f hsrc.symm
      _ = dst (e.app V ((dual s).app V y₀)) := by
        exact congrArg (fun w ↦ dst (e.app V w)) (src.symm_apply_apply _)
      _ = dst ((act s).app V (e.app V y₀)) := congrArg dst h
      _ = res s • f y := ht s (e.app V y₀)
  have h := orderedNestedLocalizedScalar_intertwines K k H U.val U.prop hV f hf (res r) (src x)
  apply dst.injective
  change dst (e.app V ((dual r).app V x)) = dst ((act r).app V (e.app V x))
  calc
    dst (e.app V ((dual r).app V x)) = f (src ((dual r).app V x)) := by
      exact congrArg (fun w ↦ dst (e.app V w)) (src.symm_apply_apply _).symm
    _ = f (res r • src x) := congrArg f (hs r x)
    _ = res r • f (src x) := h
    _ = res r • dst (e.app V x) :=
      congrArg (fun w ↦ res r • dst (e.app V w)) (src.symm_apply_apply x)
    _ = dst ((act r).app V (e.app V x)) := (ht r (e.app V x)).symm

end QtSelection.Geometry.MonomialChart.Atlas
