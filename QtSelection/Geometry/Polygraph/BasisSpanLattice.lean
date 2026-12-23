import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Intersections and sums of submodules selected from one basis
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable {R M β : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
variable (b : Module.Basis β R M)

/-- The submodule spanned by a selection of elements of a fixed basis. -/
def basisSubsetSpan (s : Set β) : Submodule R M := Submodule.span R (b '' s)

theorem basisSubsetSpan_union (s t : Set β) :
    basisSubsetSpan b (s ∪ t) = basisSubsetSpan b s ⊔ basisSubsetSpan b t := by
  rw [basisSubsetSpan, Set.image_union, Submodule.span_union]
  rfl

theorem basisSubsetSpan_iInter {γ : Type*} (s : γ → Set β) :
    basisSubsetSpan b (⋂ j, s j) = ⨅ j, basisSubsetSpan b (s j) := by
  ext x
  simp only [basisSubsetSpan, b.mem_span_image, Submodule.mem_iInf]
  constructor
  · intro h j i hi
    exact Set.mem_iInter.mp (h hi) j
  · intro h i hi
    exact Set.mem_iInter.mpr fun j ↦ h j hi

/-- The sum of two intersections of basis-selected submodules is the
intersection of their pairwise sums. -/
theorem basisSubsetSpan_iInf_sup_iInf {γ δ : Type*} (s : γ → Set β) (t : δ → Set β) :
    (⨅ j, basisSubsetSpan b (s j)) ⊔ (⨅ k, basisSubsetSpan b (t k)) =
      ⨅ pair : γ × δ, basisSubsetSpan b (s pair.1) ⊔ basisSubsetSpan b (t pair.2) := by
  simp only [← basisSubsetSpan_union, ← basisSubsetSpan_iInter]
  congr 1
  ext v
  simp only [Set.mem_union, Set.mem_iInter, Prod.forall]
  exact ⟨fun h j k ↦ h.elim (fun hs ↦ .inl (hs j)) (fun ht ↦ .inr (ht k)),
    fun h ↦ or_iff_not_imp_left.mpr fun hs k ↦ by
      classical
      obtain ⟨j, hj⟩ := not_forall.mp hs
      exact (h j k).resolve_left hj⟩

/-- A basis-selected submodule is saturated with respect to nonzero scalars
over a domain. -/
theorem mem_basisSubsetSpan_of_smul_mem [NoZeroDivisors R]
    (s : Set β) {r : R} (hr : r ≠ 0) {x : M} (hx : r • x ∈ basisSubsetSpan b s) :
    x ∈ basisSubsetSpan b s := by
  simp only [basisSubsetSpan, b.mem_span_image, map_smul] at hx ⊢
  intro i hi
  have hn := Finsupp.mem_support_iff.mp hi
  apply hx
  apply Finsupp.mem_support_iff.mpr
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact mul_ne_zero hr hn

/-- A join with a fixed basis subset distributes over arbitrary intersections
of basis subsets. -/
theorem basisSubsetSpan_iInf_sup {γ : Type*} (s : γ → Set β) (t : Set β) :
    (⨅ j, basisSubsetSpan b (s j)) ⊔ basisSubsetSpan b t =
      ⨅ j, basisSubsetSpan b (s j) ⊔ basisSubsetSpan b t := by
  simp only [← basisSubsetSpan_union, ← basisSubsetSpan_iInter]
  congr 1
  ext v
  simp only [Set.mem_union, Set.mem_iInter]
  constructor
  · intro h j
    exact h.elim (fun hs ↦ .inl (hs j)) Or.inr
  · intro h
    by_cases hv : v ∈ t
    · exact .inr hv
    · exact .inl fun j ↦ (h j).resolve_right hv

end QtSelection.Geometry.Polygraph
