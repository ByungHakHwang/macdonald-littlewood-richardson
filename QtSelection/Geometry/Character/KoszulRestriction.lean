import QtSelection.Geometry.Character.KoszulCoefficientEquiv

/-!
# Restriction of scalars for labelled Koszul homology
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Koszul

set_option quotPrecheck false
set_option hygiene false
local notation "res" => ModuleCat.restrictScalars (algebraMap A K)
local notation "c" => ComplexShape.down ℕ
set_option hygiene true

variable (A K : Type) [CommRing A] [CommRing K] [Algebra A K]
variable {B : Type} [CommRing B] [Algebra A B] [Algebra K B] [IsScalarTower A K B] {n : ℕ}

/-- Restrict scalars on the Koszul complex along either leg of a scalar tower. -/
def scalarComplexRestrictScalarsIso (a : Fin n → B) :
    scalarComplex A a ≅ ((res).mapHomologicalComplex c).obj (scalarComplex K a) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun p ↦
    ModuleCat.restrictScalarsComp'App (algebraMap A K) (algebraMap K B) (algebraMap A B)
      (IsScalarTower.algebraMap_eq A K B) ((complex (finEquations a)).X p)) ?_
  intro i j _
  exact ModuleCat.restrictScalarsComp'App_hom_naturality (algebraMap A K) (algebraMap K B)
    (algebraMap A B) (IsScalarTower.algebraMap_eq A K B) ((complex (finEquations a)).d i j)

set_option maxHeartbeats 1600000 in
/-- The scalar restriction comparison is compatible with relabelling. -/
theorem scalarComplexRestrictScalarsIso_relabel (a : Fin n → B)
    (φ : B →ₐ[K] B) (σ : Equiv.Perm (KoszulFin.{0} n))
    (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i)) :
    scalarComplexRelabel A a (φ.restrictScalars A) σ hφ ≫ (scalarComplexRestrictScalarsIso A K a).hom =
      (scalarComplexRestrictScalarsIso A K a).hom ≫
        ((res).mapHomologicalComplex c).map (scalarComplexRelabel K a φ σ hφ) := by
  ext p : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Restriction of scalars commutes with homology. -/
def restrictedHomologyIso (C : ChainComplex (ModuleCat K) ℕ) (p : ℕ) :
    (((res).mapHomologicalComplex c).obj C).homology p ≅ (res).obj (C.homology p) :=
  (C.sc p).mapHomologyIso res

/-- The homology comparison is natural in the original complex. -/
theorem restrictedHomologyIso_naturality {C D : ChainComplex (ModuleCat K) ℕ} (f : C ⟶ D) (p : ℕ) :
    HomologicalComplex.homologyMap (((res).mapHomologicalComplex c).map f) p ≫
      (restrictedHomologyIso A K D p).hom =
      (restrictedHomologyIso A K C p).hom ≫ (res).map (HomologicalComplex.homologyMap f p) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat K) c p).map f) res

end QtSelection.Geometry.Koszul
