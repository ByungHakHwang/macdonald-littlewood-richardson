import QtSelection.Geometry.Canonical.AffineQuasicoherentKernel
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Quasi-coherence of cohomology sheaves

Quasi-coherent modules on an affine scheme are associated module sheaves,
and restriction to an affine open preserves cokernels. Thus cokernels and
homology of quasi-coherent scheme modules are quasi-coherent.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open Scheme.Modules

namespace QtSelection.Geometry.Cohomology

universe u v

private theorem specCokernel_isQuasicoherent {A : CommRingCat.{u}}
    {M N : (Spec A).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N) :
    (cokernel g).IsQuasicoherent := by
  let F := tilde.functor A
  let G := moduleSpecΓFunctor (R := A)
  let η := (tilde.adjunction (R := A)).counit
  let _ : IsIso (η.app M) := inferInstanceAs (IsIso M.fromTildeΓ)
  let _ : IsIso (η.app N) := inferInstanceAs (IsIso N.fromTildeΓ)
  let e := cokernel.mapIso (F.map (G.map g)) g (asIso (η.app M)) (asIso (η.app N)) (η.naturality g)
  let d := PreservesCokernel.iso F (G.map g) ≪≫ e
  exact (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso d inferInstance

/-- A cokernel of a morphism between quasi-coherent scheme modules is quasi-coherent. -/
theorem schemeModuleCokernel_isQuasicoherent {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N) : (cokernel g).IsQuasicoherent := by
  apply isQuasicoherent_of_affineSpecRestrictions
  intro U hU
  let j := hU.fromSpec
  let F := restrictFunctor j
  let _ : F.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  let _ : PreservesColimit (parallelPair g 0) F :=
    preservesColimit_of_natIso _ (restrictFunctorIsoPullback j).symm
  have e : (cokernel (F.map g)).IsQuasicoherent := specCokernel_isQuasicoherent (F.map g)
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    (PreservesCokernel.iso F g).symm e

/-- Cycles of a complex with quasi-coherent terms are quasi-coherent. -/
theorem schemeComplexCycles_isQuasicoherent {X : Scheme.{u}}
    {ι : Type v} {c : ComplexShape ι} (K : HomologicalComplex X.Modules c) (i : ι)
    (hK : ∀ j, (K.X j).IsQuasicoherent) : (K.cycles i).IsQuasicoherent := by
  let S := K.sc i
  let _ : S.X₂.IsQuasicoherent := hK i
  let _ : S.X₃.IsQuasicoherent := hK (c.next i)
  have h := Canonical.isQuasicoherent_kernel S.g
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso S.cyclesIsoKernel.symm h

/-- The actual homology sheaf of a complex with quasi-coherent terms is quasi-coherent. -/
theorem schemeComplexHomology_isQuasicoherent {X : Scheme.{u}}
    {ι : Type v} {c : ComplexShape ι} (K : HomologicalComplex X.Modules c) (i : ι)
    (hK : ∀ j, (K.X j).IsQuasicoherent) : (K.homology i).IsQuasicoherent := by
  let S := K.sc i
  let _ : S.X₁.IsQuasicoherent := hK (c.prev i)
  let _ : S.cycles.IsQuasicoherent := schemeComplexCycles_isQuasicoherent K i hK
  let a : cokernel S.toCycles ≅ S.homology :=
    (cokernelIsCokernel S.toCycles).coconePointUniqueUpToIso S.homologyIsCokernel
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso a
    (schemeModuleCokernel_isQuasicoherent S.toCycles)

end QtSelection.Geometry.Cohomology
