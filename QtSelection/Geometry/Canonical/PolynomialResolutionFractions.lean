import QtSelection.Geometry.Canonical.PolynomialResolutionGrading
import QtSelection.Geometry.Canonical.GradedCechExactness

/-!
# The localized exactness of polynomial resolutions
-/

noncomputable section

open CategoryTheory DirectSum ProjSpaceCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {n lower length : ℕ}
variable {M N L : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (n + 1))) lower}

local notation "G[" X "]" => polynomialModuleForProj (R := R) (n := n) (lower := lower) X
local notation "H[" f "]" => polynomialModuleHomForProj (R := R) (n := n) (lower := lower) f

/-- Exactness of graded polynomial maps remains exact on each integer
component in the projective fraction model. -/
theorem polynomialModuleHomForProj_exact
    (f : FiniteGradedModule.Hom M N) (g : FiniteGradedModule.Hom N L)
    (h : Function.Exact f.toLinearMap g.toLinearMap) (d : ℤ) :
    Function.Exact ((H[f]).gradeMap d) ((H[g]).gradeMap d) := by
  rintro ⟨y, hy⟩
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := (h y).mp (congrArg Subtype.val hz)
    cases d with
    | ofNat d =>
      let : Decomposition N.grade := N.decomposition
      have hy' : y ∈ N.grade d := hy
      let xd := decompose M.grade x d
      refine ⟨⟨(xd : M.obj), xd.2⟩, ?_⟩
      apply Subtype.ext
      change f.toLinearMap (decompose M.grade x d : M.obj) = y
      rw [map_component_of_preserves_grade M.grade N.grade f.toLinearMap f.map_mem_grade, hx]
      exact decompose_of_mem_same N.grade hy'
    | negSucc d =>
      have hY : y = 0 := (mem_polynomialModuleForProj_grade_negSucc N d y).mp hy
      refine ⟨0, Subtype.ext ?_⟩
      change f.toLinearMap 0 = y
      rw [hY, map_zero]
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    exact (h y).mpr ⟨x.val, congrArg Subtype.val hx⟩

/-- A graded polynomial surjection remains surjective in each projective
fraction grading component. -/
theorem polynomialModuleHomForProj_surjective_grade
    (f : FiniteGradedModule.Hom M N) (hf : Function.Surjective f.toLinearMap) (d : ℤ) :
    Function.Surjective ((H[f]).gradeMap d) := by
  rintro ⟨y, hy⟩
  cases d with
  | ofNat d =>
    obtain ⟨x, hx, hxy⟩ := exists_homogeneous_preimage_of_surjective M.grade N.grade
      f.toLinearMap f.map_mem_grade hf (show y ∈ N.grade d from hy)
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  | negSucc d =>
    have hY : y = 0 := (mem_polynomialModuleForProj_grade_negSucc N d y).mp hy
    refine ⟨0, Subtype.ext ?_⟩
    change f.toLinearMap 0 = y
    rw [hY, map_zero]

variable (P : FiniteGradedFreeResolution M length)
variable (I : Finset (Fin (n + 1)))

/-- The actual differential on the projective fractions of each term. -/
def polynomialResolutionFractionDifferential (i : ℕ) :
    (G[P.term (i + 1)]).sec I →ₗ[R] (G[P.term i]).sec I :=
  (H[P.differential i]).secMap I

/-- The actual augmentation on the projective fractions. -/
def polynomialResolutionFractionAugmentation : (G[P.term 0]).sec I →ₗ[R] (G[M]).sec I :=
  (H[P.augmentation]).secMap I

/-- Localized fraction sections are exact in positive homological degrees. -/
theorem polynomialResolutionFraction_exact (i : ℕ) :
    Function.Exact (polynomialResolutionFractionDifferential P I (i + 1))
      (polynomialResolutionFractionDifferential P I i) :=
  GradedModule.Hom.secMap_exact _ _ _ (polynomialModuleHomForProj_exact _ _ (P.exact i))

/-- The first localized differential resolves the kernel of the local augmentation. -/
theorem polynomialResolutionFraction_exact_augmentation :
    Function.Exact (polynomialResolutionFractionDifferential P I 0)
      (polynomialResolutionFractionAugmentation P I) :=
  GradedModule.Hom.secMap_exact _ _ _ (polynomialModuleHomForProj_exact _ _ P.exact_augmentation)

/-- The induced augmentation surjects onto the projective fraction module. -/
theorem polynomialResolutionFraction_augmentation_surjective :
    Function.Surjective (polynomialResolutionFractionAugmentation P I) :=
  GradedModule.Hom.secMap_surjective _ _
    (polynomialModuleHomForProj_surjective_grade _ P.augmentation_surjective)

end QtSelection.Geometry.Canonical.ProjectiveSpace
