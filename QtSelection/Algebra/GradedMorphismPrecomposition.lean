module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Algebra.Module.GradedModule

/-!
# Precomposition with morphisms between indexed objects
-/

@[expose] public section

open CategoryTheory

namespace QtSelection.Algebra

universe u v w

variable {C : Type u} [Category.{v} C] (T : ℕ → C)
  {E : ℕ → Type w} (μ : ∀ d e, E e → (T (d + e) ⟶ T d))

/-- Transport along equality of degrees in an indexed family. -/
abbrev gradedMorphismTransition {a b : ℕ} (h : a = b) : T a ⟶ T b :=
  eqToHom (congrArg T h)

/-- Composition as a regular definition. The kernel compares the arguments of
an application of it before it unfolds the composition. -/
def gradedMorphismComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z :=
  f ≫ g

private theorem transition_comp {a b c : ℕ} (h : a = b) (h' : b = c) :
    gradedMorphismTransition T h ≫ gradedMorphismTransition T h' = gradedMorphismTransition T (h.trans h') := by
  subst b
  subst c
  simp [gradedMorphismTransition]

private theorem shiftNaturality {a b : ℕ} (h : a = b) {i : ℕ} (p : E i) :
    μ a i p ≫ gradedMorphismTransition T h =
      gradedMorphismTransition T (congrArg (· + i) h) ≫ μ b i p := by
  subst b
  simp [gradedMorphismTransition]

private theorem shiftDegreeNaturality (d : ℕ) {i j : ℕ} (h : i = j) (p : E i) :
    μ d j (h ▸ p) = gradedMorphismTransition T (congrArg (d + ·) h.symm) ≫ μ d i p := by
  subst j
  simp [gradedMorphismTransition]

/-- Precompose a morphism by a graded coordinate action, using addition in
the order degree of the scalar plus degree of the section. -/
def gradedMorphismPrecompose {i d : ℕ} (p : E i) {F : C} (f : T d ⟶ F) :
    T (i + d) ⟶ F :=
  gradedMorphismTransition T (Nat.add_comm i d) ≫ μ d i p ≫ f

/-- Associativity of homogeneous precomposition takes its degree transport
from natural-number addition. -/
theorem gradedMorphismPrecompose_mul
    (prod : ∀ {i j}, E i → E j → E (i + j))
    (μ_comp : ∀ d e f (p : E e) (q : E f),
      μ (d + e) f q ≫ μ d e p =
        gradedMorphismTransition T (Nat.add_assoc d e f) ≫ μ d (e + f) (prod p q))
    (prod_comm : ∀ {i j} (p : E i) (q : E j),
      prod q p = (Nat.add_comm i j ▸ prod p q))
    {i j k : ℕ} (p : E i) (q : E j) {F : C} (s : T k ⟶ F) :
    gradedMorphismPrecompose T μ (prod p q) s =
      gradedMorphismTransition T (Nat.add_assoc i j k) ≫
        gradedMorphismPrecompose T μ p (gradedMorphismPrecompose T μ q s) := by
  symm
  change gradedMorphismTransition T (Nat.add_assoc i j k) ≫ gradedMorphismTransition T (Nat.add_comm i (j + k)) ≫
    μ (j + k) i p ≫ gradedMorphismTransition T (Nat.add_comm j k) ≫ μ k j q ≫ s =
      gradedMorphismTransition T (Nat.add_comm (i + j) k) ≫ μ k (i + j) (prod p q) ≫ s
  rw [← Category.assoc (μ (j + k) i p) (gradedMorphismTransition T (Nat.add_comm j k)),
    shiftNaturality T μ (Nat.add_comm j k), Category.assoc,
    ← Category.assoc (μ (k + j) i p) (μ k j q), μ_comp, Category.assoc,
    prod_comm p q, shiftDegreeNaturality T μ k (Nat.add_comm i j)]
  simp only [← Category.assoc, transition_comp]

section Additive

variable [Preadditive C] [∀ i, AddCommMonoid (E i)] [GradedMonoid.GMonoid E]
  (α : ∀ d e, E e →+ (T (d + e) ⟶ T d)) (F : C)

omit [Preadditive C] in
private theorem gradedMorphismSigma_eq {a b : ℕ} (h : a = b)
    {f : T a ⟶ F} {g : T b ⟶ F} (e : f = gradedMorphismTransition T h ≫ g) :
    (GradedMonoid.mk a f : GradedMonoid (fun d ↦ T d ⟶ F)) = GradedMonoid.mk b g := by
  subst b
  exact congrArg (fun z : T a ⟶ F ↦
    (GradedMonoid.mk a z : GradedMonoid (fun d ↦ T d ⟶ F)))
      (by simpa [gradedMorphismTransition] using e)

/-- Additive polynomial-like maps between shifted objects give a graded
action on the corresponding spaces of morphisms to a fixed target. -/
@[instance_reducible]
def gradedMorphismPrecompositionGmodule
    (α_one : ∀ d, α d 0 (GradedMonoid.GOne.one (A := E)) = 𝟙 (T d))
    (α_comp : ∀ d e f (p : E e) (q : E f),
      gradedMorphismComp (α (d + e) f q) (α d e p) =
        gradedMorphismComp (gradedMorphismTransition T (Nat.add_assoc d e f))
          (α d (e + f) (GradedMonoid.GMul.mul p q)))
    (α_comm : ∀ {i j} (p : E i) (q : E j),
      GradedMonoid.GMul.mul q p = (Nat.add_comm i j ▸ GradedMonoid.GMul.mul p q)) :
    DirectSum.Gmodule E (fun d ↦ T d ⟶ F) where
  smul := fun {i j} p s ↦ gradedMorphismPrecompose T (fun d e p ↦ α d e p) (i := i) (d := j) p s
  one_smul := by
    rintro ⟨j, s⟩
    refine gradedMorphismSigma_eq T F (Nat.zero_add j) (g := s) ?_
    change gradedMorphismPrecompose T (fun d e p ↦ α d e p) (GradedMonoid.GOne.one (A := E)) s =
      gradedMorphismTransition T (Nat.zero_add j) ≫ s
    rw [gradedMorphismPrecompose, α_one]
    exact congrArg (fun z : T j ⟶ F ↦ gradedMorphismTransition T (Nat.zero_add j) ≫ z)
      (Category.id_comp s)
  mul_smul := by
    rintro ⟨i, p⟩ ⟨j, q⟩ ⟨k, s⟩
    refine gradedMorphismSigma_eq T F (Nat.add_assoc i j k) ?_
    exact gradedMorphismPrecompose_mul T (fun d e p ↦ α d e p) GradedMonoid.GMul.mul α_comp α_comm p q s
  smul_add := by
    intro i j p s t
    simp only [gradedMorphismPrecompose, Preadditive.comp_add]
  smul_zero := by
    intro i j p
    simp only [gradedMorphismPrecompose, Limits.comp_zero]
  add_smul := by
    intro i j p q s
    simp only [gradedMorphismPrecompose, map_add, Preadditive.add_comp, Preadditive.comp_add]
  zero_smul := by
    intro i j s
    simp only [gradedMorphismPrecompose, map_zero, Limits.comp_zero, Limits.zero_comp]

end Additive

end QtSelection.Algebra
