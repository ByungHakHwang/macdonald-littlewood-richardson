import QtSelection.Geometry.Character.KoszulRestriction

/-!
# Comparison with a prescribed fibre Koszul complex
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

set_option quotPrecheck false
set_option hygiene false
local notation "c" => ComplexShape.down ℕ
local notation "res" => ModuleCat.restrictScalars (algebraMap A K)
local notation "W" => ModuleCat.of A K
set_option hygiene true

variable (A K : Type) [CommRing A] [CommRing K] [Algebra A K]
variable {B F : Type} [CommRing B] [CommRing F] [Algebra A B] [Algebra A F] [Algebra K F]
  [IsScalarTower A K F] {n : ℕ}

variable (a : Fin n → B) (b : Fin n → F) (e : (B ⊗[A] K) ≃ₐ[A] F) (he : e ∘ (algebraMap B (B ⊗[A] K) ∘ a) = b)
variable {C : ChainComplex (ModuleCat K) ℕ} (q : C ≅ scalarComplex K b)

/-- The resolution after tensoring agrees with the prescribed fibre complex. -/
def scalarTensorComplexComparison : scalarTensorComplex A a W ≅ ((res).mapHomologicalComplex c).obj C :=
  scalarTensorComplexIsoBaseChange A K a ≪≫
    scalarComplexAlgEquivOfEquations A e (algebraMap B (B ⊗[A] K) ∘ a) b he ≪≫
    scalarComplexRestrictScalarsIso A K b ≪≫ ((res).mapHomologicalComplex c).mapIso q.symm

/-- The comparison preserves any label action carried by the coefficient
algebra, and the given identification of the fibre complex. -/
theorem scalarTensorComplexComparison_relabel (σ : Equiv.Perm (KoszulFin.{0} n))
    (φ : B →ₐ[A] B) (ψ : F →ₐ[K] F)
    (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i))
    (hψ : ∀ i, ψ (finEquations b i) = finEquations b (σ i))
    (hc : Function.Semiconj e (scalarBaseChangeRelabel A K φ) (ψ.restrictScalars A))
    (f : C ⟶ C) (hf : f ≫ q.hom = q.hom ≫ scalarComplexRelabel K b ψ σ hψ) :
    ((tensorLeft W).mapHomologicalComplex c).map (scalarComplexRelabel A a φ σ hφ) ≫
        (scalarTensorComplexComparison A K a b e he q).hom =
      (scalarTensorComplexComparison A K a b e he q).hom ≫ ((res).mapHomologicalComplex c).map f := by
  have h₁ := scalarTensorComplexIsoBaseChange_relabel A K a φ σ hφ
  have h₂ := scalarComplexAlgEquivOfEquations_relabel A e (algebraMap B (B ⊗[A] K) ∘ a) b he
    (scalarBaseChangeRelabel A K φ) (ψ.restrictScalars A) hc σ
    (fun i ↦ by
      change Algebra.TensorProduct.map φ (AlgHom.id A K)
          (finEquations a i ⊗ₜ[A] (1 : K)) = finEquations a (σ i) ⊗ₜ[A] (1 : K)
      rw [Algebra.TensorProduct.map_tmul, hφ]
      rfl) hψ
  have h₃ := scalarComplexRestrictScalarsIso_relabel A K b ψ σ hψ
  have h₄ : scalarComplexRelabel K b ψ σ hψ ≫ q.inv = q.inv ≫ f := by
    rw [← cancel_epi q.hom, ← reassoc_of% hf]
    simp
  have h₄' := congrArg (((res).mapHomologicalComplex c).map) h₄
  simp only [Functor.map_comp] at h₄'
  simp only [scalarTensorComplexComparison, Iso.trans_hom, Category.assoc, Functor.mapIso_hom, Iso.symm_hom]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄']

/-- The canonical fibre comparison together with its equivariance identity. -/
def scalarTensorComplexComparisonWithRelabel (σ : Equiv.Perm (KoszulFin.{0} n))
    (φ : B →ₐ[A] B) (ψ : F →ₐ[K] F)
    (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i))
    (hψ : ∀ i, ψ (finEquations b i) = finEquations b (σ i))
    (hc : Function.Semiconj e (scalarBaseChangeRelabel A K φ) (ψ.restrictScalars A))
    (f : C ⟶ C) (hf : f ≫ q.hom = q.hom ≫ scalarComplexRelabel K b ψ σ hψ) :
    {j : scalarTensorComplex A a W ≅ ((res).mapHomologicalComplex c).obj C //
      ((tensorLeft W).mapHomologicalComplex c).map (scalarComplexRelabel A a φ σ hφ) ≫ j.hom =
        j.hom ≫ ((res).mapHomologicalComplex c).map f} :=
  ⟨scalarTensorComplexComparison A K a b e he q,
    scalarTensorComplexComparison_relabel A K a b e he q σ φ ψ hφ hψ hc f hf⟩

end QtSelection.Geometry.Koszul
