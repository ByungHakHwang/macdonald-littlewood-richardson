import QtSelection.Geometry.Polygraph.PolynomialCoordinateCuts
import QtSelection.Geometry.Polygraph.BasisSpanLattice
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Coordinate and coefficient cuts compatible with a common basis
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (A σ : Type*) [CommRing A]

local notation "P" => MvPolynomial σ A

/-- A pure coordinate and coefficient cut is tested at exactly the monomials
that avoid its erased variables. -/
theorem mem_polynomialVariableIdeal_sup_coeff_iff (s : Set σ) (I : Ideal A) (p : P) :
    p ∈ polynomialVariableIdeal A σ s ⊔ I.map (C : A →+* P) ↔
      ∀ d : σ →₀ ℕ, (∀ i ∈ s, d i = 0) → p.coeff d ∈ I := by
  classical
  constructor
  · intro hp d hd
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
    have hz : a.coeff d = 0 := by
      by_contra h
      obtain ⟨i, hi, hne⟩ := MvPolynomial.mem_ideal_span_X_image.mp ha d
        (MvPolynomial.mem_support_iff.mpr h)
      exact hne (hd i hi)
    rw [AddMonoidAlgebra.coeff_add]
    change a.coeff d + b.coeff d ∈ I
    rw [hz, zero_add]
    exact (mem_polynomialCoefficientIdeal_iff A σ I b).mp hb d
  · intro hp
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro d hd
    by_cases he : ∀ i ∈ s, (d : σ →₀ ℕ) i = 0
    · apply (le_sup_right : I.map (C : A →+* P) ≤ _)
      rw [← mul_one (p.coeff d), ← C_mul_monomial]
      exact (I.map (C : A →+* P)).mul_mem_right _ (Ideal.mem_map_of_mem _ (hp d he))
    · push Not at he
      obtain ⟨i, hi, hne⟩ := he
      apply (le_sup_left : polynomialVariableIdeal A σ s ≤ _)
      apply MvPolynomial.mem_ideal_span_X_image.mpr
      intro d' hd'
      obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
      exact ⟨i, hi, hne⟩

variable {R β : Type*} [CommRing R] [Algebra R A]
variable (b : Module.Basis β R A)

/-- Polynomial monomials with coefficients from the given module basis. -/
def polynomialCoefficientBasis :
    Module.Basis ((σ →₀ ℕ) × β) R P :=
  ((Finsupp.basis fun _ : σ →₀ ℕ ↦ b).reindex (Equiv.sigmaEquivProd _ _)).map
    (AddMonoidAlgebra.coeffLinearEquiv R).symm

private theorem polynomialCoefficientBasis_repr (p : P) (d : σ →₀ ℕ) (i : β) :
    (polynomialCoefficientBasis A σ b).repr p (d, i) = b.repr (p.coeff d) i := rfl

private def coefficientSelection (s : Set σ) (t : Set β) : Set ((σ →₀ ℕ) × β) :=
  {x | (∃ i ∈ s, x.1 i ≠ 0) ∨ x.2 ∈ t}

private theorem polynomialVariableIdeal_sup_coeff_eq_basisSubsetSpan
    (s : Set σ) (I : Ideal A) (t : Set β) (hI : I.restrictScalars R = basisSubsetSpan b t) :
    (polynomialVariableIdeal A σ s ⊔ I.map (C : A →+* P)).restrictScalars R =
      basisSubsetSpan (polynomialCoefficientBasis A σ b) (coefficientSelection σ s t) := by
  classical
  ext p
  change p ∈ polynomialVariableIdeal A σ s ⊔ I.map (C : A →+* P) ↔
    p ∈ basisSubsetSpan (polynomialCoefficientBasis A σ b) (coefficientSelection σ s t)
  rw [mem_polynomialVariableIdeal_sup_coeff_iff, basisSubsetSpan, Module.Basis.mem_span_image]
  have h (d : σ →₀ ℕ) : p.coeff d ∈ I ↔ ↑(b.repr (p.coeff d)).support ⊆ t := by
    change p.coeff d ∈ I.restrictScalars R ↔ _
    rw [hI, basisSubsetSpan, Module.Basis.mem_span_image]
  simp only [h, Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff,
    Prod.forall, polynomialCoefficientBasis_repr, coefficientSelection, Set.mem_ofPred_eq]
  constructor
  · intro hp d i hi
    by_cases hd : ∀ j ∈ s, d j = 0
    · exact .inr (hp d hd i hi)
    · push Not at hd
      exact .inl hd
  · intro hp d hd i hi
    exact (hp d i hi).resolve_left (fun ⟨j, hj, hn⟩ ↦ hn (hd j hj))

private theorem restrictScalars_ideal_iInf {η : Type*} (I : η → Ideal P) :
    (⨅ i, I i).restrictScalars R = ⨅ i, (I i).restrictScalars R := by
  ext p
  change p ∈ (⨅ i, I i : Ideal P) ↔ p ∈ (⨅ i, (I i).restrictScalars R : Submodule R P)
  simp only [Ideal.mem_iInf, Submodule.mem_iInf, Submodule.restrictScalars_mem]

/-- A compatible coefficient cut together with a variable cut uses a subset
of the polynomial basis. -/
theorem exists_basisSubsetSpan_polynomialVariableIdeal_sup_coeff
    (s : Set σ) (I : Ideal A) (t : Set β) (hI : I.restrictScalars R = basisSubsetSpan b t) :
    ∃ u, (polynomialVariableIdeal A σ s ⊔ I.map (C : A →+* P)).restrictScalars R =
      basisSubsetSpan (polynomialCoefficientBasis A σ b) u :=
  ⟨_, polynomialVariableIdeal_sup_coeff_eq_basisSubsetSpan A σ b s I t hI⟩

/-- If a collection of ideals is expressed as subsets of one module basis,
their intersection is expressed as the intersection of those subsets. -/
theorem restrictScalars_ideal_iInf_eq_basisSubsetSpan {η : Type*}
    (bP : Module.Basis β R P) (I : η → Ideal P) (s : η → Set β)
    (h : ∀ i, (I i).restrictScalars R = basisSubsetSpan bP (s i)) :
    (⨅ i, I i).restrictScalars R = basisSubsetSpan bP (⋂ i, s i) := by
  rw [restrictScalars_ideal_iInf, basisSubsetSpan_iInter]
  exact congrArg iInf (funext h)

/-- Two arbitrary intersections of these compatible cuts sum to the
intersection of the pairwise sums. -/
theorem polynomialVariableIdeal_sup_coeff_iInf_sup_iInf
    {γ δ : Type*} (s : γ → Set σ) (t : δ → Set σ)
    (I : γ → Ideal A) (J : δ → Ideal A)
    (u : γ → Set β) (v : δ → Set β)
    (hI : ∀ j, (I j).restrictScalars R = basisSubsetSpan b (u j))
    (hJ : ∀ k, (J k).restrictScalars R = basisSubsetSpan b (v k)) :
    (⨅ j, polynomialVariableIdeal A σ (s j) ⊔ (I j).map (C : A →+* P)) ⊔
      (⨅ k, polynomialVariableIdeal A σ (t k) ⊔ (J k).map (C : A →+* P)) =
    ⨅ p : γ × δ, polynomialVariableIdeal A σ (s p.1 ∪ t p.2) ⊔
      (I p.1 ⊔ J p.2).map (C : A →+* P) := by
  have hSup (L M : Ideal P) : (L ⊔ M).restrictScalars R =
      L.restrictScalars R ⊔ M.restrictScalars R := Submodule.restrictScalars_sup R _ _
  have hPair (p : γ × δ) :
      polynomialVariableIdeal A σ (s p.1 ∪ t p.2) ⊔ (I p.1 ⊔ J p.2).map (C : A →+* P) =
        (polynomialVariableIdeal A σ (s p.1) ⊔ (I p.1).map (C : A →+* P)) ⊔
        (polynomialVariableIdeal A σ (t p.2) ⊔ (J p.2).map (C : A →+* P)) := by
    simp only [polynomialVariableIdeal, Set.image_union, Ideal.span_union, Ideal.map_sup]
    ac_rfl
  let S (j : γ) := polynomialVariableIdeal A σ (s j) ⊔ (I j).map (C : A →+* P)
  let T (k : δ) := polynomialVariableIdeal A σ (t k) ⊔ (J k).map (C : A →+* P)
  have hs (j : γ) : (S j).restrictScalars R =
      basisSubsetSpan (polynomialCoefficientBasis A σ b) (coefficientSelection σ (s j) (u j)) :=
    polynomialVariableIdeal_sup_coeff_eq_basisSubsetSpan A σ b _ _ _ (hI j)
  have ht (k : δ) : (T k).restrictScalars R =
      basisSubsetSpan (polynomialCoefficientBasis A σ b) (coefficientSelection σ (t k) (v k)) :=
    polynomialVariableIdeal_sup_coeff_eq_basisSubsetSpan A σ b _ _ _ (hJ k)
  apply Submodule.restrictScalars_injective R
  rw [funext hPair]
  change ((⨅ j, S j) ⊔ (⨅ k, T k)).restrictScalars R =
    (⨅ p : γ × δ, S p.1 ⊔ T p.2).restrictScalars R
  simp only [hSup, restrictScalars_ideal_iInf, hs, ht]
  exact basisSubsetSpan_iInf_sup_iInf (polynomialCoefficientBasis A σ b)
    (fun j ↦ coefficientSelection σ (s j) (u j))
    (fun k ↦ coefficientSelection σ (t k) (v k))

end QtSelection.Geometry.Polygraph
