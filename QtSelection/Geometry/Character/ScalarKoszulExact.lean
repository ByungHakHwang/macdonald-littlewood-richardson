import QtSelection.Geometry.Character.KoszulScalarSemilinear

/-!
# Point Tor from the restricted Koszul complex exact in positive degrees
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace QtSelection.Geometry.Koszul


variable (R : Type u) [CommRing R] {B : Type u} [CommRing B] [Algebra R B] {n : ℕ}

local notation "res" => ModuleCat.restrictScalars (algebraMap R B)
local notation "shape" => ComplexShape.down ℕ

private theorem projective_of_coefficient_basis [Module.Projective R B]
    {N : ModuleCat.{u} B} {ι : Type u} (b : Module.Basis ι B N) :
    Projective ((res).obj N) := by
  classical
  let X := (res).obj N
  let e : X ≃ₗ[R] (ι →₀ B) :=
    { b.repr.toAddEquiv with
      map_smul' := fun r z ↦ by
        change b.repr ((algebraMap R B r) • (show N from z)) = r • b.repr (show N from z)
        rw [map_smul]
        ext i
        simp [Finsupp.smul_apply, Algebra.smul_def] }
  let : Module.Projective R (ι →₀ B) := Module.Projective.of_equiv' (finsuppLequivDFinsupp R).symm
  let : Module.Projective R X := Module.Projective.of_equiv' e.symm
  infer_instance

/-- An algebra projective over its base gives a projective resolution over
the base whenever its coordinate Koszul complex is exact in positive degrees. -/
def scalarProjectiveResolutionOfExactAtSucc [Module.Projective R B]
    (a : Fin n → B) (ha : ∀ p : ℕ, (complex (finEquations a)).ExactAt (p + 1)) :
    ProjectiveResolution (restrictedQuotient R a) where
  complex := scalarComplex R a
  projective p := projective_of_coefficient_basis R (gradeBasis B (KoszulFin.{u} n) p)
  π := scalarAugmentationChainMap R a
  quasiIso := by
    let P := projectiveResolutionOfExactAtSucc a ha
    change QuasiIso (((res).mapHomologicalComplex shape).map P.π ≫
      (HomologicalComplex.singleMapHomologicalComplex res shape 0).hom.app _)
    infer_instance

variable (σ : R ≃+* R) (τ : B ≃+* B)
variable (h : τ.toRingHom.comp (algebraMap R B) = (algebraMap R B).comp σ.toRingHom)
variable (K : Type u) [CommRing K] [Algebra R K]
variable (hσ : ∀ r, algebraMap R K (σ r) = algebraMap R K r)

end QtSelection.Geometry.Koszul
