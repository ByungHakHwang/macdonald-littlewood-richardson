import QtSelection.Geometry.Canonical.ProjectiveNegativeQuasicoherence
import QtSelection.Upstream.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal

/-!
# Quasicoherence of finite twist biproducts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u v


attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A finite biproduct of quasicoherent module sheaves is quasicoherent. -/
theorem isQuasicoherent_finiteSheafBiproduct {X : Scheme.{u}} {ι : Type v} [Fintype ι]
    (F : ι → X.Modules) [∀ i, (F i).IsQuasicoherent] :
    ((⨁ F)).IsQuasicoherent := by
  apply isQuasicoherent_of_affineSpecRestrictions
  intro U hU
  let j := hU.fromSpec
  let H := restrictFunctor j
  let L := tilde.functor Γ(X, U)
  let A : ι → ModuleCat Γ(X, U) := fun i => (moduleSpecΓFunctor (R := Γ(X, U))).obj (H.obj (F i))
  let a (i : ι) : H.obj (F i) ≅ L.obj (A i) := (asIso (H.obj (F i)).fromTildeΓ).symm
  let ea : Discrete.functor (fun i : ι ↦ H.obj (F i)) ≅
      Discrete.functor (fun i : ι ↦ L.obj (A i)) := Discrete.natIso (fun i ↦ a i.as)
  let e : H.obj (⨁ F) ≅ L.obj (∐ A) :=
    H.mapIso (biproduct.isoCoproduct F) ≪≫ PreservesCoproduct.iso H F ≪≫
      HasColimit.isoOfNatIso ea ≪≫
      (PreservesCoproduct.iso L A).symm
  have h : (L.obj (∐ A)).IsQuasicoherent := inferInstance
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso e.symm h

set_option synthInstance.maxHeartbeats 180000 in
/-- The finite biproduct of native negative twist sheaves is quasicoherent. -/
instance projectiveTwistSheafBiproduct_isQuasicoherent
    (R : Type u) [CommRing R] (m : ℕ) {I : Type v} [Fintype I] (a : I → ℕ) :
    (⨁ fun i : I ↦ negativeTwistingSheaf R (m + 1) (a i)).IsQuasicoherent := by
  let _ : ∀ i : I, (negativeTwistingSheaf R (m + 1) (a i)).IsQuasicoherent :=
    fun i ↦ negativeTwistingSheaf_isQuasicoherent R (m + 1) (a i)
  exact isQuasicoherent_finiteSheafBiproduct (fun i : I ↦ negativeTwistingSheaf R (m + 1) (a i))

end QtSelection.Geometry.Canonical.ProjectiveSpace
