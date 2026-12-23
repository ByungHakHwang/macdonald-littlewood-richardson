import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Additivity and linearity of the left derived functors

The sum and the scalar multiple of lifts to projective resolutions lift
the corresponding operations on morphisms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

variable {C D : Type*} [Category* C] [Abelian C] [HasProjectiveResolutions C]
  [Category* D] [Abelian D]

/-- A left derived functor of an additive functor is additive. -/
theorem leftDerived_additive (F : C ⥤ D) [F.Additive] (p : ℕ) : (F.leftDerived p).Additive where
  map_add {X Y} f g := by
    let P := projectiveResolution X
    let Q := projectiveResolution Y
    let φ := P.lift f Q
    let ψ := P.lift g Q
    have hφ : φ ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map f :=
      ProjectiveResolution.lift_commutes f P Q
    have hψ : ψ ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map g :=
      ProjectiveResolution.lift_commutes g P Q
    have hsum : (φ + ψ) ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map (f + g) := by
      rw [Preadditive.add_comp, hφ, hψ, Functor.map_add, Preadditive.comp_add]
    rw [Functor.leftDerived_map_eq F p (f + g) (φ + ψ) hsum,
      Functor.leftDerived_map_eq F p f φ hφ, Functor.leftDerived_map_eq F p g ψ hψ,
      Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

section Linear

variable (R : Type*) [Semiring R] [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]

omit [HasProjectiveResolutions C] in
private theorem single₀_map_smul {X Y : C} (f : X ⟶ Y) (r : R) :
    (ChainComplex.single₀ C).map (r • f) = r • (ChainComplex.single₀ C).map f := by
  ext
  simp only [ChainComplex.single₀_map_f_zero, HomologicalComplex.smul_f_apply]
  rfl

private theorem homologyFunctor_linear (p : ℕ) :
    (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) p).Linear R := by
  let _ : (HomologicalComplex.shortComplexFunctor D (ComplexShape.down ℕ) p).Linear R :=
    ⟨fun _ _ ↦ by ext <;> rfl⟩
  exact Functor.linear_of_iso R (HomologicalComplex.homologyFunctorIso D (ComplexShape.down ℕ) p).symm

/-- A left derived functor of a linear additive functor is linear. -/
theorem leftDerived_linear (F : C ⥤ D) [F.Additive] [F.Linear R] (p : ℕ) :
    (F.leftDerived p).Linear R where
  map_smul {X Y} f r := by
    let _ := homologyFunctor_linear (D := D) R p
    let P := projectiveResolution X
    let Q := projectiveResolution Y
    let φ := P.lift f Q
    have hφ : φ ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map f :=
      ProjectiveResolution.lift_commutes f P Q
    have hmul : (r • φ) ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map (r • f) := by
      rw [Linear.smul_comp, hφ, single₀_map_smul R, Linear.comp_smul]
    rw [Functor.leftDerived_map_eq F p (r • f) (r • φ) hmul,
      Functor.leftDerived_map_eq F p f φ hφ, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

end Linear

end QtSelection.Geometry.Character
