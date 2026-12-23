import QtSelection.Upstream.Stacks.CechComplex

/-!
# Čech complexes indexed by strictly increasing tuples

Restriction to the increasing tuples is a map of cochain complexes.
Its degreewise projection is split by extension by zero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.CategoryTheory.CechComplex

namespace QtSelection.Geometry.Cohomology.IncreasingCech

universe u v a w t

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type a} [Category.{w} A] [Preadditive A] [HasProducts.{t} A]
  {ι : Type t} [Preorder ι] (U : ι → C) (P : Cᵒᵖ ⥤ A)

/-- Strictly increasing tuples indexing the alternating forms of Čech cochains. -/
abbrev Index (ι : Type t) [Preorder ι] (n : ℕ) := {x : Fin (n + 1) → ι // StrictMono x}

/-- Omit the entry with index `i` from the tuple. -/
def omitAt {n : ℕ} (x : Index ι (n + 1)) (i : Fin (n + 2)) : Index ι n :=
  ⟨x.val ∘ i.succAbove, x.property.comp (Fin.strictMono_succAbove i)⟩

/-- The product of the section objects over increasing tuples of length `n + 1`. -/
def term (n : ℕ) : A :=
  ∏ᶜ fun x : Index ι n ↦ P.obj (op (inter U x.val))

/-- Projection to one component of the increasing product. -/
def projection {n : ℕ} (x : Index ι n) : term U P n ⟶ P.obj (op (inter U x.val)) := Pi.π _ x

omit [Preadditive A] in
private theorem term_hom_ext {n : ℕ} {T : A} {f g : T ⟶ term U P n}
    (h : ∀ x, f ≫ projection U P x = g ≫ projection U P x) : f = g := Pi.hom_ext _ _ h

/-- Restrict the indexing tuples of an ordinary Čech cochain to the increasing tuples. -/
def restrictDegree (n : ℕ) : (((cechComplexFunctor U).obj P).X n) ⟶ term U P n :=
  Pi.lift fun x : Index ι n ↦ π U P n x.val

@[reassoc (attr := simp)]
theorem restrictDegree_projection (n : ℕ) (x : Index ι n) :
    restrictDegree U P n ≫ projection U P x = π U P n x.val :=
  Pi.lift_comp_π _ _

/-- Extend the cochain by zero at the non-increasing tuples.
This provides a section in each degree. -/
def extendDegree (n : ℕ) : term U P n ⟶ ((cechComplexFunctor U).obj P).X n := by
  classical
  exact Stacks.CategoryTheory.CechComplex.lift U P fun x ↦
    if hx : StrictMono x then projection U P ⟨x, hx⟩ else 0

@[reassoc (attr := simp)]
theorem extendDegree_restrictDegree (n : ℕ) :
    extendDegree U P n ≫ restrictDegree U P n = 𝟙 _ := by
  classical
  apply term_hom_ext U P
  rintro ⟨x, hx⟩
  simp only [Category.assoc, restrictDegree_projection, Category.id_comp, extendDegree,
    lift_comp_π, dite_eq_left hx]

/-- The alternating sum of face restrictions on the increasing intersections. -/
def differential (n : ℕ) : term U P n ⟶ term U P (n + 1) :=
  Pi.lift fun x : Index ι (n + 1) ↦ ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    (projection U P (omitAt x i) ≫ P.map (interMap U x.val i.succAbove).op)

@[reassoc (attr := simp)]
theorem differential_projection (n : ℕ) (x : Index ι (n + 1)) :
    differential U P n ≫ projection U P x =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        (projection U P (omitAt x i) ≫ P.map (interMap U x.val i.succAbove).op) :=
  Pi.lift_comp_π _ _

theorem restrictDegree_comm (n : ℕ) :
    restrictDegree U P n ≫ differential U P n =
      ((cechComplexFunctor U).obj P).d n (n + 1) ≫ restrictDegree U P (n + 1) := by
  apply term_hom_ext U P
  intro x
  rw [Category.assoc, Category.assoc, restrictDegree_projection, differential_projection, d_comp_π]
  simp only [Preadditive.comp_sum, Preadditive.comp_zsmul, ← Category.assoc,
    restrictDegree_projection]
  rfl

/-- Consecutive differentials compose to zero by reducing along the ordinary Čech complex. -/
theorem differential_squared (n : ℕ) : differential U P n ≫ differential U P (n + 1) = 0 := by
  have : Epi (restrictDegree U P n) := epi_of_epi_fac (extendDegree_restrictDegree U P n)
  apply (cancel_epi (restrictDegree U P n)).mp
  rw [← Category.assoc, restrictDegree_comm, Category.assoc, restrictDegree_comm,
    ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp, comp_zero]


/-- The Čech complex indexed by the strictly increasing tuples. -/
def complex : CochainComplex A ℕ :=
  CochainComplex.of (term U P) (differential U P) (differential_squared U P)

/-- Restriction to strictly increasing indexing tuples is a map of cochain complexes. -/
def restrict : (cechComplexFunctor U).obj P ⟶ complex U P :=
  CochainComplex.ofHom (restrictDegree U P) fun n ↦ by
    simpa only [complex, CochainComplex.of_d] using restrictDegree_comm U P n

end QtSelection.Geometry.Cohomology.IncreasingCech
