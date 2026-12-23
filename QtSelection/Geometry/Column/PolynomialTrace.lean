module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Permutation traces on homogeneous polynomial spaces

Renaming variables permutes the degree-`d` monomial basis. Its trace counts
exponent vectors whose coordinates are constant on each permutation cycle.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Geometry.Column

open MvPolynomial

/-- Exponent vectors of a prescribed total degree. -/
abbrev DegreeExponent (α : Type*) (d : ℕ) := {a : α →₀ ℕ // a.degree = d}

instance degreeExponentFintype {α : Type*} [Finite α] (d : ℕ) : Fintype (DegreeExponent α d) :=
  (Finsupp.finite_of_degree_eq (σ := α) d).fintype

variable {α : Type*} (K : Type*) [CommRing K] (d : ℕ)

/-- The monomials of total degree `d` form a basis of the homogeneous subspace. -/
def homogeneousMonomialBasis : Module.Basis (DegreeExponent α d) K (homogeneousSubmodule α K d) :=
  (Finsupp.basisSingleOne : Module.Basis (DegreeExponent α d) K (DegreeExponent α d →₀ K)).map
    ((LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported α K d)).trans
      (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) {a : α →₀ ℕ | a.degree = d})).symm

@[simp]
theorem homogeneousMonomialBasis_apply (a : DegreeExponent α d) :
    ((homogeneousMonomialBasis K d a : homogeneousSubmodule α K d) : MvPolynomial α K) =
      monomial a.val 1 := by
  rw [homogeneousMonomialBasis, Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
  change AddMonoidAlgebra.ofCoeff
    ((Finsupp.supportedEquivFinsupp (R := K) {a : α →₀ ℕ | a.degree = d}).symm
      (Finsupp.single a 1)).val = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

/-- Relabelling restricts to an endomorphism of each degree. -/
def homogeneousRename (σ : Equiv.Perm α) : Module.End K (homogeneousSubmodule α K d) :=
  (rename (R := K) σ).toLinearMap.restrict (fun _ hp ↦ IsHomogeneous.rename_isHomogeneous hp)

@[simp]
theorem homogeneousRename_apply (σ : Equiv.Perm α) (p : homogeneousSubmodule α K d) :
    ((homogeneousRename K d σ p : homogeneousSubmodule α K d) : MvPolynomial α K) =
      rename σ p.val := rfl

/-- Renaming acts on the exponent indexing a homogeneous monomial. -/
def renameDegreeExponent (σ : Equiv.Perm α) (a : DegreeExponent α d) : DegreeExponent α d :=
  ⟨a.val.mapDomain σ, (Finsupp.degree_mapDomain σ a.val).trans a.property⟩

@[simp]
theorem homogeneousRename_basis (σ : Equiv.Perm α) (a : DegreeExponent α d) :
    homogeneousRename K d σ (homogeneousMonomialBasis K d a) =
      homogeneousMonomialBasis K d (renameDegreeExponent d σ a) := by
  apply Subtype.ext
  simp [rename_monomial, renameDegreeExponent]

/-- The trace of a permutation on degree `d` counts its fixed monomials in that degree. -/
theorem trace_homogeneousRename [Finite α] (σ : Equiv.Perm α) :
    LinearMap.trace K (homogeneousSubmodule α K d) (homogeneousRename K d σ) =
      (Nat.card {a : DegreeExponent α d // a.val.mapDomain σ = a.val} : K) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K (homogeneousMonomialBasis K d)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, homogeneousRename_basis,
    Module.Basis.repr_self_apply]
  simp only [Subtype.ext_iff, renameDegreeExponent]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_ite]
  simp

/-- A fixed exponent vector is constant on the cycles of the variable permutation. -/
theorem exponent_mapDomain_eq_iff_constant_on_cycles [Finite α] (σ : Equiv.Perm α)
    (a : α →₀ ℕ) : a.mapDomain σ = a ↔ ∀ i j : α, σ.SameCycle i j → a i = a j := by
  constructor
  · intro h i j hij
    have hs (k : α) : a (σ k) = a k := by
      rw [← DFunLike.congr_fun h (σ k), Finsupp.mapDomain_apply_of_injective σ.injective]
    obtain ⟨m, rfl⟩ := hij.exists_nat_pow_eq
    clear hij
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hs]
      exact ih
  · intro h
    ext j
    rw [Finsupp.mapDomain_equiv_apply]
    exact h _ _ ⟨1, by simp⟩

end QtSelection.Geometry.Column
