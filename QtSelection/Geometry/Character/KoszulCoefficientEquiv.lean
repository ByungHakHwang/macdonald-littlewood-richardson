import QtSelection.Geometry.Character.KoszulLabelBaseChange

/-!
# Koszul complexes under a coefficient-algebra isomorphism
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Koszul

variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
  {n : ℕ}

variable (R)

/-- Apply an algebra isomorphism to each subset coefficient of a Koszul term. -/
def scalarGradeAlgEquiv (e : B ≃ₐ[R] C) (a : Fin n → B) (p : ℕ) :
    (scalarComplex R a).X p ≃ₗ[R] (scalarComplex R (e ∘ a)).X p where
  toFun z := gradeMapCoefficients e.toAlgHom p z
  invFun z := gradeMapCoefficients e.symm.toAlgHom p z
  left_inv z := by
    let v : grade B (KoszulFin.{0} n) p := z
    change gradeMapCoefficients e.symm.toAlgHom p (gradeMapCoefficients e.toAlgHom p v) = v
    apply Subtype.ext
    ext s
    simp only [gradeMapCoefficients_val, Finsupp.mapRange_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  right_inv z := by
    let v : grade C (KoszulFin.{0} n) p := z
    change gradeMapCoefficients e.toAlgHom p (gradeMapCoefficients e.symm.toAlgHom p v) = v
    apply Subtype.ext
    ext s
    simp only [gradeMapCoefficients_val, Finsupp.mapRange_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  map_add' x y := (gradeMapCoefficients e.toAlgHom p).map_add x y
  map_smul' r z := by
    let v : grade B (KoszulFin.{0} n) p := z
    change gradeMapCoefficients e.toAlgHom p ((algebraMap R B r) • v) =
      (algebraMap R C r) • gradeMapCoefficients e.toAlgHom p v
    apply Subtype.ext
    ext s
    simp only [gradeMapCoefficients_val, Finsupp.mapRange_apply, Submodule.coe_smul, Finsupp.smul_apply,
      smul_eq_mul, map_mul, AlgHom.commutes]

/-- A coefficient-algebra isomorphism identifies the two restricted Koszul complexes. -/
def scalarComplexAlgEquiv (e : B ≃ₐ[R] C) (a : Fin n → B) :
    scalarComplex R a ≅ scalarComplex R (e ∘ a) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun p ↦ (scalarGradeAlgEquiv R e a p).toModuleIso) ?_
  intro i j hij
  have h : j + 1 = i := hij
  subst i
  rw [scalarComplex_d_succ, scalarComplex_d_succ]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change gradeBoundary (finEquations (e ∘ a)) j (gradeMapCoefficients e.toAlgHom (j + 1) z) =
    gradeMapCoefficients e.toAlgHom j (gradeBoundary (finEquations a) j z)
  exact (gradeMapCoefficients_gradeBoundary e.toAlgHom (finEquations a) j z).symm

/-- An isomorphism that intertwines the coefficient permutations also
intertwines relabelling on the two complexes. -/
theorem scalarComplexAlgEquiv_relabel (e : B ≃ₐ[R] C) (a : Fin n → B)
    (φ : B →ₐ[R] B) (ψ : C →ₐ[R] C) (h : Function.Semiconj e φ ψ)
    (σ : Equiv.Perm (KoszulFin.{0} n)) (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i))
    (hψ : ∀ i, ψ (finEquations (e ∘ a) i) = finEquations (e ∘ a) (σ i)) :
    scalarComplexRelabel R a φ σ hφ ≫ (scalarComplexAlgEquiv R e a).hom =
      (scalarComplexAlgEquiv R e a).hom ≫ scalarComplexRelabel R (e ∘ a) ψ σ hψ := by
  ext p : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change gradeMapCoefficients e.toAlgHom p (gradeRelabel φ σ p z) =
    gradeRelabel ψ σ p (gradeMapCoefficients e.toAlgHom p z)
  exact gradeMapCoefficients_gradeRelabel e.toAlgHom φ ψ h σ p z

/-- Compare to a prescribed system of equations with the same images. -/
def scalarComplexAlgEquivOfEquations (e : B ≃ₐ[R] C) (a : Fin n → B) (b : Fin n → C)
    (hb : e ∘ a = b) : scalarComplex R a ≅ scalarComplex R b := by
  subst b
  exact scalarComplexAlgEquiv R e a

/-- Relabelling commutes with the comparison to the prescribed system. -/
theorem scalarComplexAlgEquivOfEquations_relabel
    (e : B ≃ₐ[R] C) (a : Fin n → B) (b : Fin n → C) (hb : e ∘ a = b)
    (φ : B →ₐ[R] B) (ψ : C →ₐ[R] C) (h : Function.Semiconj e φ ψ)
    (σ : Equiv.Perm (KoszulFin.{0} n)) (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i))
    (hψ : ∀ i, ψ (finEquations b i) = finEquations b (σ i)) :
    scalarComplexRelabel R a φ σ hφ ≫ (scalarComplexAlgEquivOfEquations R e a b hb).hom =
      (scalarComplexAlgEquivOfEquations R e a b hb).hom ≫ scalarComplexRelabel R b ψ σ hψ := by
  subst b
  exact scalarComplexAlgEquiv_relabel R e a φ ψ h σ hφ hψ

end QtSelection.Geometry.Koszul
