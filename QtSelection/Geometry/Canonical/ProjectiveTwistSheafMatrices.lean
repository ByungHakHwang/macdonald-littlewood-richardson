import QtSelection.Geometry.Canonical.ProjectiveNegativeMultiplication
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMatrixEntry

/-!
# Matrices of scheme module morphisms

A matrix between finite families of scheme modules induces a map between their
biproducts. On each open, projections identify its action with the matrix of
the original section maps.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u i j k

variable {X : Scheme.{u}} {I : Type i} {J : Type j} {K : Type k}
  [Fintype I] [Fintype J] [Fintype K]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- The actual finite biproduct of a family of scheme modules. -/
abbrev finiteSheafBiproduct (M : I → X.Modules) : X.Modules := ⨁ M

/-- The projection from the biproduct to one summand. -/
abbrev finiteSheafBiproductπ (M : I → X.Modules) (i : I) : finiteSheafBiproduct M ⟶ M i :=
  biproduct.π M i

/-- The inclusion of one summand into the biproduct. -/
abbrev finiteSheafBiproductι (M : I → X.Modules) (i : I) : M i ⟶ finiteSheafBiproduct M :=
  biproduct.ι M i

/-- The sheaf morphism with entries `A j i` from summand `i` to summand `j`. -/
def finiteSheafMatrixMap (M : I → X.Modules) (N : J → X.Modules)
    (A : ∀ j i, M i ⟶ N j) : finiteSheafBiproduct M ⟶ finiteSheafBiproduct N :=
  biproduct.desc fun i => biproduct.lift fun j => A j i

@[reassoc (attr := simp)]
theorem finiteSheafMatrixMap_π (M : I → X.Modules) (N : J → X.Modules)
    (A : ∀ j i, M i ⟶ N j) (j : J) :
    finiteSheafMatrixMap M N A ≫ finiteSheafBiproductπ N j = biproduct.desc (A j) := by
  apply biproduct.hom_ext'
  intro i
  simp [finiteSheafMatrixMap]

@[reassoc (attr := simp)]
theorem finiteSheafMatrixMap_ι (M : I → X.Modules) (N : J → X.Modules)
    (A : ∀ j i, M i ⟶ N j) (i : I) :
    finiteSheafBiproductι M i ≫ finiteSheafMatrixMap M N A = biproduct.lift (fun j => A j i) := by
  simp [finiteSheafMatrixMap]

@[reassoc (attr := simp)]
theorem finiteSheafMatrixMap_component (M : I → X.Modules) (N : J → X.Modules)
    (A : ∀ j i, M i ⟶ N j) (j : J) (i : I) :
    finiteSheafBiproductι M i ≫ finiteSheafMatrixMap M N A ≫ finiteSheafBiproductπ N j =
      A j i := by simp

/-- The components determine any morphism between the indicated biproducts. -/
theorem finiteSheafMatrix_hom_ext (M : I → X.Modules) (N : J → X.Modules)
    {f g : finiteSheafBiproduct M ⟶ finiteSheafBiproduct N}
    (h : ∀ j i, finiteSheafBiproductι M i ≫ f ≫ finiteSheafBiproductπ N j =
      finiteSheafBiproductι M i ≫ g ≫ finiteSheafBiproductπ N j) : f = g := by
  apply biproduct.hom_ext
  intro j
  exact biproduct.hom_ext' _ _ (h j)

omit [Fintype I] in
private theorem sheaf_sum_app_apply {G H : X.Modules} (A : I → (G ⟶ H))
    (s : Finset I) (U : X.Opens) (x : Γ(G, U)) :
    (∑ i ∈ s, A i).app U x = ∑ i ∈ s, (A i).app U x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Hom.add_app, Finset.sum_insert hi]
    change (A i).app U x + (∑ j ∈ s, A j).app U x = _
    rw [ih]

/-- Projections identify sections of the biproduct with families of sections,
linearly over the ring of functions on the open. -/
def finiteSheafSectionsEquiv (M : I → X.Modules) (U : X.Opens) :
    Γ(finiteSheafBiproduct M, U) ≃ₗ[Γ(X, U)] (∀ i, Γ(M i, U)) where
  toFun x i := (finiteSheafBiproductπ M i).app U x
  invFun x := ∑ i, (finiteSheafBiproductι M i).app U (x i)
  map_add' x y := funext fun i => map_add ((finiteSheafBiproductπ M i).app U).hom x y
  map_smul' r x := funext fun i => (finiteSheafBiproductπ M i).app_smul r x
  left_inv x := by
    have ht := congrArg (fun f : finiteSheafBiproduct M ⟶ finiteSheafBiproduct M => f.app U x)
      (biproduct.total (f := M))
    simpa only [sheaf_sum_app_apply, Hom.comp_app, AddCommGrpCat.comp_apply, Hom.id_app,
      AddCommGrpCat.id_apply] using ht
  right_inv x := by
    classical
    funext i
    change (finiteSheafBiproductπ M i).app U
      (∑ j, (finiteSheafBiproductι M j).app U (x j)) = x i
    rw [map_sum]
    simp only [← AddCommGrpCat.comp_apply, ← Hom.comp_app]
    rw [Finset.sum_eq_single i]
    · simp only [biproduct.ι_π_self, Hom.id_app, AddCommGrpCat.id_apply]
    · intro j _ hj
      simp only [biproduct.ι_π_ne M hj, Hom.zero_app, AddCommGrpCat.zero_apply]
    · exact fun h => (h (Finset.mem_univ _)).elim

@[simp]
theorem finiteSheafSectionsEquiv_apply (M : I → X.Modules) (U : X.Opens)
    (x : Γ(finiteSheafBiproduct M, U)) (i : I) :
    finiteSheafSectionsEquiv M U x i = (finiteSheafBiproductπ M i).app U x := rfl

/-- On every open, the sheaf matrix acts by summing the section maps of its entries. -/
theorem finiteSheafMatrixMap_app (M : I → X.Modules) (N : J → X.Modules)
    (A : ∀ j i, M i ⟶ N j) (U : X.Opens) (x : Γ(finiteSheafBiproduct M, U)) (j : J) :
    finiteSheafSectionsEquiv N U ((finiteSheafMatrixMap M N A).app U x) j =
      ∑ i, (A j i).app U (finiteSheafSectionsEquiv M U x i) := by
  simp only [finiteSheafSectionsEquiv_apply, ← AddCommGrpCat.comp_apply, ← Hom.comp_app,
    finiteSheafMatrixMap_π, biproduct.desc_eq, sheaf_sum_app_apply]

section Projective

variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R
local notation "P" => projectiveSpace R (m + 1)
local notation "Twist" => negativeTwistingSheaf R (m + 1)

/-- Each homogeneous matrix entry acts by the corresponding map of negative twist sheaves. -/
def projectiveTwistMatrixEntrySheaf {a b : ℕ} (p : ProjectiveTwistMatrixEntry R m a b) :
    Twist a ⟶ Twist b := by
  rcases p with _ | ⟨e, he, p⟩
  · exact 0
  · subst a
    exact negativeTwistMultiplication R (m + 1) b e p

@[simp]
theorem projectiveTwistMatrixEntrySheaf_zero (a b : ℕ) :
    projectiveTwistMatrixEntrySheaf R m (.zero : ProjectiveTwistMatrixEntry R m a b) = 0 := rfl

set_option maxHeartbeats 800000 in
theorem projectiveTwistMatrixEntrySheaf_polynomial {a b : ℕ} (e : ℕ) (h : a = b + e)
    (p : 𝒜 e) :
    projectiveTwistMatrixEntrySheaf R m (.polynomial e h p) =
      eqToHom (congrArg (Twist) h) ≫ negativeTwistMultiplication R (m + 1) b e p := by
  have h₀ : a = b + e := h
  subst h₀
  let q : Twist (b + e) ⟶ Twist b := negativeTwistMultiplication R (m + 1) b e p
  change q = 𝟙 (Twist (b + e)) ≫ q
  exact (Category.id_comp q).symm

@[simp]
theorem projectiveTwistMatrixEntrySheaf_polynomial_app (b e : ℕ) (p : 𝒜 e)
    (U : (P).Opens) (x : Γ(Twist (b + e), U)) :
    (projectiveTwistMatrixEntrySheaf R m (.polynomial e (rfl : b + e = b + e) p)).app U x =
      negativeTwistMultiplicationSections R (m + 1) b e p U x := rfl

/-- The actual sheaf biproduct of a finite family of negative twists. -/
abbrev projectiveTwistSheafBiproduct (a : I → ℕ) : (P).Modules :=
  finiteSheafBiproduct (fun i => Twist (a i))

/-- A homogeneous polynomial matrix gives a map between the actual twist biproducts. -/
def projectiveTwistSheafMatrixMap (a : I → ℕ) (b : J → ℕ)
    (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j)) :
    projectiveTwistSheafBiproduct R m a ⟶ projectiveTwistSheafBiproduct R m b :=
  finiteSheafMatrixMap (fun i => Twist (a i)) (fun j => Twist (b j))
    (fun j i => projectiveTwistMatrixEntrySheaf R m (p j i))

/-- On every open, the homogeneous matrix acts on families of actual sections
through the entry maps and finite sums. -/
theorem projectiveTwistSheafMatrixMap_app (a : I → ℕ) (b : J → ℕ)
    (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j)) (U : (P).Opens)
    (x : Γ(projectiveTwistSheafBiproduct R m a, U)) (j : J) :
    finiteSheafSectionsEquiv (fun k => Twist (b k)) U
        ((projectiveTwistSheafMatrixMap R m a b p).app U x) j =
      ∑ i, (projectiveTwistMatrixEntrySheaf R m (p j i)).app U
        (finiteSheafSectionsEquiv (fun k => Twist (a k)) U x i) :=
  finiteSheafMatrixMap_app _ _ _ U x j

end Projective

end QtSelection.Geometry.Canonical.ProjectiveSpace
