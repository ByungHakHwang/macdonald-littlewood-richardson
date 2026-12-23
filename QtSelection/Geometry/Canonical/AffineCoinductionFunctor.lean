import QtSelection.Geometry.Canonical.AffineCoinduction
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Categorical coextension and the affine relative dual

Identify the explicit coinduced module with the canonical right adjoint
of restriction of scalars in the module category. When the algebra
is projective over the base, coextension preserves epimorphisms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Canonical

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

private def restrictedAlgebraEquiv :
    (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A) ≃ₗ[R] A where
  toFun a := a
  invFun a := a
  map_add' _ _ := rfl
  map_smul' r a := by
    change algebraMap R A r * (show A from a) = r • (show A from a)
    exact (Algebra.smul_def r (show A from a)).symm

/-- The categorical coextension object with its algebra action is the
explicit coinduced module. -/
def affineCoinducedEquivCoextendScalars (V : ModuleCat.{u} R) :
    AffineCoinduced R A V ≃ₗ[A] (ModuleCat.coextendScalars (algebraMap R A)).obj V where
  toFun f := (ModuleCat.CoextendScalars.equiv _ V).symm
    (f.eval.comp (restrictedAlgebraEquiv R A).toLinearMap)
  invFun f := (AffineCoinduced.linearEquiv R A V).symm
    ((ModuleCat.CoextendScalars.equiv _ V f).comp (restrictedAlgebraEquiv R A).symm.toLinearMap)
  left_inv f := by
    apply AffineCoinduced.ext
    intro a
    simp
  right_inv f := by
    apply ModuleCat.CoextendScalars.ext
    apply LinearMap.ext
    intro a
    simp
  map_add' f g := by
    apply ModuleCat.CoextendScalars.ext
    apply LinearMap.ext
    intro a
    change (f + g).eval a = f.eval a + g.eval a
    rfl
  map_smul' a f := by
    apply ModuleCat.CoextendScalars.ext
    apply LinearMap.ext
    intro b
    let c := restrictedAlgebraEquiv R A b
    change (a • f).eval c = f.eval (c * a)
    exact (AffineCoinduced.eval_smul a f c).trans (congrArg f.eval (mul_comm a c))

@[simp]
theorem affineCoinducedEquivCoextendScalars_apply (V : ModuleCat.{u} R)
    (f : AffineCoinduced R A V) (a : A) :
    affineCoinducedEquivCoextendScalars R A V f a = f.eval a := rfl

/-- On the structure module, the right adjoint of scalar restriction
is the relative dual with the multiplication action. -/
def affineAlgebraDualIsoCoextendScalars :
    ModuleCat.of A (affineAlgebraDual R A) ≅
      (ModuleCat.coextendScalars (algebraMap R A)).obj (ModuleCat.of R R) :=
  (affineCoinducedEquivCoextendScalars R A (ModuleCat.of R R)).toModuleIso

/-- Projectivity over the base makes scalar coextension preserve
epimorphisms. It already preserves limits as a right adjoint. -/
theorem coextendScalars_preservesEpimorphisms [Module.Projective R A] :
    (ModuleCat.coextendScalars.{u, u, u} (algebraMap R A)).PreservesEpimorphisms where
  preserves {V W} g hg := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    let eV := affineCoinducedEquivCoextendScalars R A V
    let eW := affineCoinducedEquivCoextendScalars R A W
    let τ := (eW.symm z).eval
    obtain ⟨f, hf⟩ := Module.projective_lifting_property g.hom τ
      ((ModuleCat.epi_iff_surjective g).mp hg)
    refine ⟨eV ((AffineCoinduced.linearEquiv R A V).symm f), ?_⟩
    apply ModuleCat.CoextendScalars.ext
    apply LinearMap.ext
    intro a
    let b : A := a
    change g (f b) = z b
    exact (LinearMap.congr_fun hf b).trans
      (congrArg (fun t : (ModuleCat.coextendScalars (algebraMap R A)).obj W ↦ t b)
        (eW.apply_symm_apply z))

private instance coextendScalarsAdditive :
    (ModuleCat.coextendScalars.{u, u, u} (algebraMap R A)).Additive where
  map_add := by
    intro V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply ModuleCat.CoextendScalars.ext
    exact LinearMap.ext fun _ ↦ rfl

/-- Scalar coextension for a projective algebra has zero positive right
derived functors. -/
theorem isZero_rightDerived_coextendScalars [Module.Projective R A] (V : ModuleCat.{u} R)
    (i : ℕ) :
    IsZero (((ModuleCat.coextendScalars.{u, u, u} (algebraMap R A)).rightDerived (i + 1)).obj V) := by
  let F := ModuleCat.coextendScalars.{u, u, u} (algebraMap R A)
  let : PreservesLimitsOfSize.{0, 0} F :=
    (ModuleCat.restrictCoextendScalarsAdj (algebraMap R A)).rightAdjoint_preservesLimits
  let : F.PreservesEpimorphisms := coextendScalars_preservesEpimorphisms R A
  let : F.PreservesHomology := F.preservesHomology_of_preservesEpis_and_kernels
  let I := InjectiveResolution.of V
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj F (i + 1))
  change IsZero (((F.mapHomologicalComplex _).obj I.cocomplex).homology (i + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  apply (HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 2)
    (by simp) (by simp only [CochainComplex.next]; rfl)).2
  exact (I.exact_succ i).map F

end QtSelection.Geometry.Canonical
