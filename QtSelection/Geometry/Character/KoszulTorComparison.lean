import QtSelection.Geometry.Character.KoszulTensorComparison
import QtSelection.Geometry.Character.LinearChainModuleHomology

/-!
# Equivariant Tor from a specialized linear Koszul complex
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence

namespace QtSelection.Geometry.Koszul

open Character

set_option quotPrecheck false
set_option hygiene false
local notation "c" => ComplexShape.down ℕ
local notation "res" => ModuleCat.restrictScalars (algebraMap A K)
local notation "W" => ModuleCat.of A K
set_option hygiene true

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable {B : Type} [CommRing B] [Algebra A B] [Module.Projective A B] {n : ℕ}
variable {V : ℕ → Type} [∀ p, AddCommGroup (V p)] [∀ p, Module K (V p)]
variable (C : LinearChain K V)

variable (a : Fin n → B) (ha : IsWeaklyRegular B (List.ofFn a))
variable (j : scalarTensorComplex A a (ModuleCat.of A K) ≅
  ((ModuleCat.restrictScalars (algebraMap A K)).mapHomologicalComplex (ComplexShape.down ℕ)).obj C.toChainComplex)

/-- The specialized coordinate resolution computes the homology of the explicit linear complex. -/
def scalarTorIsoLinearChainHomology (p : ℕ) :
    ((Tor (ModuleCat A) p).obj W).obj (restrictedQuotient A a) ≅
      (res).obj (ModuleCat.of K (C.homology p)) :=
  torIsoScalarTensorComplexHomology A a ha W p ≪≫
    HomologicalComplex.homologyMapIso j p ≪≫
    restrictedHomologyIso A K C.toChainComplex p ≪≫ (res).mapIso (C.moduleHomologyIso p)

/-- Equivariant comparison on complexes gives equivariant comparison on Tor. -/
theorem scalarTorIsoLinearChainHomology_relabel
    (φ : B →ₐ[A] B) (σ : Equiv.Perm (KoszulFin.{0} n))
    (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i)) (F : C.Action)
    (hj : ((tensorLeft W).mapHomologicalComplex c).map (scalarComplexRelabel A a φ σ hφ) ≫ j.hom =
      j.hom ≫ ((res).mapHomologicalComplex c).map F.toChainMap) (p : ℕ) :
    ((Tor (ModuleCat A) p).obj W).map (restrictedQuotientRelabel A a φ σ hφ) ≫
        (scalarTorIsoLinearChainHomology A K C a ha j p).hom =
      (scalarTorIsoLinearChainHomology A K C a ha j p).hom ≫
        (res).map (ModuleCat.ofHom (F.onHomology p)) := by
  have h₁ := torIsoScalarTensorComplexHomology_relabel A a ha W p φ σ hφ
  have h₂ := congrArg (fun f ↦ HomologicalComplex.homologyMap f p) hj
  simp only [HomologicalComplex.homologyMap_comp] at h₂
  have h₃ := restrictedHomologyIso_naturality A K F.toChainMap p
  have h₄ := congrArg ((res).map) (F.moduleHomologyIso_naturality p)
  simp only [Functor.map_comp] at h₄
  simp only [scalarTorIsoLinearChainHomology, Iso.trans_hom, HomologicalComplex.homologyMapIso_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]

/-- A specialized Tor isomorphism equipped with the homology equivariance identity. -/
def scalarTorIsoLinearChainHomologyWithRelabel
    (φ : B →ₐ[A] B) (σ : Equiv.Perm (KoszulFin.{0} n))
    (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i)) (F : C.Action)
    (hj : ((tensorLeft W).mapHomologicalComplex c).map (scalarComplexRelabel A a φ σ hφ) ≫ j.hom =
      j.hom ≫ ((res).mapHomologicalComplex c).map F.toChainMap) (p : ℕ) :
    {e : ((Tor (ModuleCat A) p).obj W).obj (restrictedQuotient A a) ≅
        (res).obj (ModuleCat.of K (C.homology p)) //
      ((Tor (ModuleCat A) p).obj W).map (restrictedQuotientRelabel A a φ σ hφ) ≫ e.hom =
        e.hom ≫ (res).map (ModuleCat.ofHom (F.onHomology p))} :=
  ⟨scalarTorIsoLinearChainHomology A K C a ha j p,
    scalarTorIsoLinearChainHomology_relabel A K C a ha j φ σ hφ F hj p⟩

end QtSelection.Geometry.Koszul
