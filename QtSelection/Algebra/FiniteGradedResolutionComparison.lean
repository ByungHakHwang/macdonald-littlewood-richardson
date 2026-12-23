module

public import QtSelection.Algebra.FiniteGradedFreeResolution

/-!
# Comparison maps between homogeneous free resolutions

Degreewise exactness gives homogeneous preimages of the images of the
source basis vectors. Extending these choices gives a degree-preserving
chain map lifting a map of resolved modules.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum

namespace QtSelection.Algebra.FiniteGradedFreeResolution

open FiniteGradedModule

universe u

variable {R : Type u} [CommRing R] {ringGrade : ℕ → AddSubmonoid R} {lower : ℕ}
variable {M N : FiniteGradedModule ringGrade lower} {lP lQ : ℕ}
variable (P : FiniteGradedFreeResolution M lP) (Q : FiniteGradedFreeResolution N lQ)

/-- A degree-preserving map of augmented resolutions lifting the given map. -/
structure Comparison (f : Hom M N) where
  component : ∀ i, Hom (P.term i) (Q.term i)
  differential_comm : ∀ i x,
    (Q.differential i).toLinearMap ((component (i + 1)).toLinearMap x) =
      (component i).toLinearMap ((P.differential i).toLinearMap x)
  augmentation_comm : ∀ x,
    Q.augmentation.toLinearMap ((component 0).toLinearMap x) =
      f.toLinearMap (P.augmentation.toLinearMap x)

section Construct

variable [GradedRing ringGrade]

/-- Extend chosen homogeneous lifts of the images of the basis elements. -/
def liftThrough {X Y Z : FiniteGradedModule ringGrade lower}
    (b : HomogeneousBasis X) (f : Hom X Z) (p : Hom Y Z)
    (h : ∀ i, ∃ y ∈ Y.grade (b.degree i), p.toLinearMap y = f.toLinearMap (b.basis i)) :
    {g : Hom X Y // ∀ x, p.toLinearMap (g.toLinearMap x) = f.toLinearMap x} := by
  let y (i : Fin b.rank) : Y.obj := (h i).choose
  let g : Hom X Y :=
    { toLinearMap := b.basis.constr R y
      map_mem_grade := by
        intro d x hx
        have hc := basisEquivFun_mem_of_homogeneous ringGrade X.grade b.degree b.basis b.mem_grade hx
        rw [Module.Basis.constr_apply_fintype, ← homogeneousFreeMap_apply]
        exact homogeneousFreeMap_mem ringGrade Y.grade b.degree y
          (fun i ↦ (h i).choose_spec.1) hc }
  have hg : p.toLinearMap.comp g.toLinearMap = f.toLinearMap := by
    apply b.basis.ext
    intro i
    change p.toLinearMap ((b.basis.constr R y) (b.basis i)) = f.toLinearMap (b.basis i)
    rw [Module.Basis.constr_basis]
    exact (h i).choose_spec.2
  exact ⟨g, LinearMap.congr_fun hg⟩

private def firstComponent (f : Hom M N) :
    {g : Hom (P.term 0) (Q.term 0) // ∀ x,
      Q.augmentation.toLinearMap (g.toLinearMap x) = f.toLinearMap (P.augmentation.toLinearMap x)} :=
  liftThrough (P.homogeneousBasis 0) (f.comp P.augmentation) Q.augmentation
    (fun i ↦ Q.augmentation_surjective_grade
      ((f.comp P.augmentation).map_mem_grade _ _ ((P.homogeneousBasis 0).mem_grade i)))

private def nextComponent (i : ℕ) (g : Hom (P.term i) (Q.term i))
    (h : ∀ {d} {y : (Q.term i).obj}, y ∈ (Q.term i).grade d →
      (∃ x, y = g.toLinearMap ((P.differential i).toLinearMap x)) →
        ∃ z ∈ (Q.term (i + 1)).grade d, (Q.differential i).toLinearMap z = y) :
    {k : Hom (P.term (i + 1)) (Q.term (i + 1)) // ∀ x,
      (Q.differential i).toLinearMap (k.toLinearMap x) = g.toLinearMap ((P.differential i).toLinearMap x)} :=
  liftThrough (P.homogeneousBasis (i + 1)) (g.comp (P.differential i)) (Q.differential i)
    (fun a ↦ h ((g.comp (P.differential i)).map_mem_grade _ _ ((P.homogeneousBasis (i + 1)).mem_grade a))
      ⟨(P.homogeneousBasis (i + 1)).basis a, rfl⟩)

private def comparisonSquares (f : Hom M N) (i : ℕ) :
    Σ' (g : Hom (P.term i) (Q.term i)) (k : Hom (P.term (i + 1)) (Q.term (i + 1))),
      ∀ x, (Q.differential i).toLinearMap (k.toLinearMap x) = g.toLinearMap ((P.differential i).toLinearMap x) :=
  match i with
  | 0 =>
    let g := firstComponent P Q f
    let k := nextComponent P Q 0 g.val (fun hy ⟨x, hx⟩ ↦ by
      apply (Q.exact_augmentation_grade hy).mp
      rw [hx, g.property, P.exact_augmentation.apply_apply_eq_zero, map_zero])
    ⟨g.val, k.val, k.property⟩
  | i + 1 =>
    let s := comparisonSquares f i
    let k := nextComponent P Q (i + 1) s.2.1 (fun hy ⟨x, hx⟩ ↦ by
      apply (Q.exact_grade i hy).mp
      rw [hx, s.2.2, (P.exact i).apply_apply_eq_zero, map_zero])
    ⟨s.2.1, k.val, k.property⟩

/-- Any degree-preserving map lifts to a degree-preserving chain map between
chosen homogeneous free resolutions of any finite lengths. -/
@[no_expose]
def liftComparison (f : Hom M N) : Comparison P Q f where
  component i := (comparisonSquares P Q f i).1
  differential_comm i := (comparisonSquares P Q f i).2.2
  augmentation_comm := (firstComponent P Q f).property

end Construct

namespace Comparison

variable {P Q} {f : Hom M N} (c : Comparison P Q f)

/-- The underlying chain map of ordinary modules. -/
def chainMap : P.complex ⟶ Q.complex where
  f i := (c.component i).morphism
  comm' i j h := by
    change j + 1 = i at h
    subst i
    rw [complex_d, complex_d]
    apply ModuleCat.hom_ext
    ext x
    exact c.differential_comm j x

@[simp]
theorem chainMap_f (i : ℕ) : c.chainMap.f i = (c.component i).morphism := rfl

/-- The degree zero comparison commutes with the original augmentations. -/
@[reassoc]
theorem augmentation_morphism_comm :
    c.chainMap.f 0 ≫ Q.augmentation.morphism = P.augmentation.morphism ≫ f.morphism := by
  apply ModuleCat.hom_ext
  ext x
  exact c.augmentation_comm x

end Comparison

end QtSelection.Algebra.FiniteGradedFreeResolution
