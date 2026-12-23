import QtSelection.Geometry.Character.HaimanAxisKoszulTerms
import QtSelection.Geometry.Character.KoszulExteriorZeroAction
import QtSelection.Geometry.Character.KoszulScalarResolution
import QtSelection.Geometry.Character.KoszulAlgebraMap

/-!
# Relabelling the Koszul resolution over a base ring

An algebra homomorphism that permutes the equations acts on the
coefficient factor, with the same permutation on the exterior factors.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence

namespace QtSelection.Geometry.Koszul

open Character

variable {R B ι : Type} [CommRing R] [CommRing B] [Algebra R B] [Fintype ι] [LinearOrder ι]

/-- Relabelling of the subset-basis Koszul term for an algebra map. -/
def gradeRelabel (φ : B →ₐ[R] B) (σ : Equiv.Perm ι) (p : ℕ) :
    grade B ι p →ₗ[R] grade B ι p :=
  ((gradeMap B ι p (axisKoszulCoordinateMap B ι σ 1)).restrictScalars R).comp
    (gradeMapCoefficients φ p)

theorem gradeRelabel_gradeBoundary (φ : B →ₐ[R] B) (σ : Equiv.Perm ι) (c : ι → B)
    (hc : ∀ i, φ (c i) = c (σ i)) (p : ℕ) (z : grade B ι (p + 1)) :
    gradeBoundary c p (gradeRelabel φ σ (p + 1) z) =
      gradeRelabel φ σ p (gradeBoundary c p z) := by
  let g := axisKoszulCoordinateMap B ι σ 1
  have hcov : (coordinateCovector c).comp g = coordinateCovector (φ ∘ c) := by
    apply (Pi.basisFun B ι).ext
    intro i
    change (coordinateCovector c) (axisKoszulCoordinateMap B ι σ 1 (Pi.basisFun B ι i)) = _
    rw [axisKoszulCoordinateMap_basis, one_smul, coordinateCovector_apply_basis, coordinateCovector_apply_basis]
    exact (hc i).symm
  simp only [gradeRelabel, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    gradeMapCoefficients_gradeBoundary]
  exact gradeBoundary_gradeMap_of_covector (φ ∘ c) c p g hcov _

variable (R) {n : ℕ}

private def restrictEndomorphism (P : ModuleCat.{0} B) [Module R P] [IsScalarTower R B P]
    (f : P →ₗ[R] P) : (ModuleCat.restrictScalars (algebraMap R B)).obj P ⟶
      (ModuleCat.restrictScalars (algebraMap R B)).obj P := by
  let Q := (ModuleCat.restrictScalars (algebraMap R B)).obj P
  let g : Q →ₗ[R] Q :=
    { f.toAddMonoidHom with
      map_smul' := fun r x ↦ by
        change f ((algebraMap R B r) • (show P from x)) = (algebraMap R B r) • f (show P from x)
        exact (congrArg f (IsScalarTower.algebraMap_smul B r (show P from x))).trans
          ((f.map_smul r (show P from x)).trans (IsScalarTower.algebraMap_smul B r _).symm) }
  exact @ModuleCat.ofHom R _ Q Q Q.isAddCommGroup Q.isModule Q.isAddCommGroup Q.isModule g

/-- The induced endomorphism of the restricted-scalar Koszul complex. -/
def scalarComplexRelabel (a : Fin n → B) (φ : B →ₐ[R] B)
    (σ : Equiv.Perm (KoszulFin.{0} n)) (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i)) :
    scalarComplex R a ⟶ scalarComplex R a where
  f p := restrictEndomorphism R (ModuleCat.of B (grade B (KoszulFin.{0} n) p))
    (gradeRelabel φ σ p)
  comm' i j hij := by
    have h : j + 1 = i := hij
    subst i
    rw [scalarComplex_d_succ R]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact gradeRelabel_gradeBoundary φ σ (finEquations a) hφ j z

private theorem quotientRelabel_preserves_ideal (a : Fin n → B) (φ : B →ₐ[R] B)
    (σ : Equiv.Perm (KoszulFin.{0} n)) (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i)) :
    Ideal.span (Set.range (finEquations a)) ≤
        RingHom.ker ((Ideal.Quotient.mkₐ R (Ideal.span (Set.range (finEquations a)))).comp φ).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change Ideal.Quotient.mk _ (φ (finEquations a i)) = 0
  rw [hφ]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨σ i, rfl⟩)

/-- The corresponding label action on the quotient by the equations. -/
def restrictedQuotientRelabel (a : Fin n → B) (φ : B →ₐ[R] B)
    (σ : Equiv.Perm (KoszulFin.{0} n)) (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i)) :
    restrictedQuotient R a ⟶ restrictedQuotient R a :=
  restrictEndomorphism R (ModuleCat.of B (B ⧸ Ideal.span (Set.range (finEquations a))))
    (Ideal.Quotient.liftₐ (Ideal.span (Set.range (finEquations a)))
    ((Ideal.Quotient.mkₐ R _).comp φ)
    (fun _ hx ↦ quotientRelabel_preserves_ideal R a φ σ hφ hx)).toLinearMap

/-- The degree-zero augmentation intertwines the two relabelling maps. -/
theorem scalarComplexRelabel_augmentation (a : Fin n → B) (φ : B →ₐ[R] B)
    (σ : Equiv.Perm (KoszulFin.{0} n)) (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i)) :
    (scalarComplexRelabel R a φ σ hφ).f 0 ≫ (scalarAugmentationChainMap R a).f 0 =
      (scalarAugmentationChainMap R a).f 0 ≫ restrictedQuotientRelabel R a φ σ hφ := by
  rw [scalarAugmentationChainMap_f_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change Ideal.Quotient.mk (Ideal.span (Set.range (finEquations a))) (gradeZeroEquiv (gradeRelabel φ σ 0 z)) =
    Ideal.Quotient.mk (Ideal.span (Set.range (finEquations a))) (φ (gradeZeroEquiv z))
  have h : gradeRelabel φ σ 0 z = gradeMapCoefficients φ 0 z := by
    change gradeMap B (KoszulFin.{0} n) 0 (axisKoszulCoordinateMap B (KoszulFin.{0} n) σ 1)
      (gradeMapCoefficients φ 0 z) = _
    rw [gradeMap_zero, LinearMap.id_apply]
  rw [h]
  rfl

/-- Relabelling the quotient acts on its Tor groups by the relabelling of
the actual Koszul resolution. -/
theorem torIsoScalarTensorComplexHomology_relabel [Module.Projective R B]
    (a : Fin n → B) (ha : IsWeaklyRegular B (List.ofFn a)) (M : ModuleCat.{0} R) (p : ℕ)
    (φ : B →ₐ[R] B) (σ : Equiv.Perm (KoszulFin.{0} n))
    (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i)) :
    ((Tor (ModuleCat.{0} R) p).obj M).map (restrictedQuotientRelabel R a φ σ hφ) ≫
        (torIsoScalarTensorComplexHomology R a ha M p).hom =
      (torIsoScalarTensorComplexHomology R a ha M p).hom ≫
        HomologicalComplex.homologyMap
          ((tensorLeft M).mapHomologicalComplex (ComplexShape.down ℕ) |>.map
            (scalarComplexRelabel R a φ σ hφ)) p :=
  torIsoScalarTensorComplexHomology_hom_naturality_quotient R a ha a ha M p
    (restrictedQuotientRelabel R a φ σ hφ) (scalarComplexRelabel R a φ σ hφ)
    (scalarComplexRelabel_augmentation R a φ σ hφ)

end QtSelection.Geometry.Koszul
