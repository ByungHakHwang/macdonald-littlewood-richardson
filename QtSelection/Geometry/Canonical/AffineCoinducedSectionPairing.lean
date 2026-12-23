import QtSelection.Geometry.Canonical.AffineCoinducedBilinearEvaluation
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# A coinduced bilinear pairing through section coordinates
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {S T : Type u} [CommRing S] [CommRing T] (f : S →+* T)
  (A V : Type u) [CommRing A] [Algebra T A] [AddCommGroup V] [Module T V] (W : ModuleCat.{u} T)
  (d : (A ⊗[T] V) ≃ₗ[A] AffineCoinduced T A W)
  {G P M : ModuleCat.{u} S}
  (g : G ≅ (ModuleCat.restrictScalars f).obj (ModuleCat.of T (A ⊗[T] V)))
  (a : P ≅ (ModuleCat.restrictScalars f).obj (ModuleCat.of T A))
  (w : M ≅ (ModuleCat.restrictScalars f).obj W)

/-- Transport a native coinduction pairing to the actual section modules. -/
def affineCoinducedSectionPairing : G →ₗ[S] P →ₗ[S] M := by
  letI : Algebra S T := f.toAlgebra
  letI : Module S (A ⊗[T] V) := Module.compHom _ f
  letI : Module S A := Module.compHom A f
  letI : Module S W := Module.compHom W f
  letI : IsScalarTower S T (A ⊗[T] V) := ⟨fun r t x ↦ mul_smul (f r) t x⟩
  letI : IsScalarTower S T A := ⟨fun r t x ↦ mul_smul (f r) t x⟩
  letI : IsScalarTower S T W := ⟨fun r t x ↦ mul_smul (f r) t x⟩
  exact ((affineCoinducedBilinearEvaluation (S := S) (d.toLinearMap.restrictScalars T)).compl₁₂
    g.hom.hom a.hom.hom).compr₂ w.inv.hom

end QtSelection.Geometry.Canonical
