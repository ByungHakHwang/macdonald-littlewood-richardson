module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Projection

/-!
# Quotient bases from a subset of a basis

The basis vectors outside the given subset descend to a basis of the
quotient by the span of that subset.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Polygraph

open Module

variable {K M ι : Type*} [CommRing K] [AddCommGroup M] [Module K M]

/-- The quotient by the span of a subset of a basis has the complementary
basis, indexed by the surviving indices. -/
def basisQuotientSpanComplement (b : Basis ι K M) (P : Submodule K M) (s : Set ι)
    (hP : P = Submodule.span K (b '' s)) : Basis {i // i ∉ s} K (M ⧸ P) := by
  let v : {i // i ∉ s} → M := fun i => b i.1
  let Q := Submodule.span K (Set.range v)
  have hv : Set.range v = b '' sᶜ := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
  have hPQ : IsCompl P Q := by
    change IsCompl P (Submodule.span K (Set.range v))
    rw [hP, hv]
    exact b.linearIndependent.isCompl_span_image b.span_eq isCompl_compl
  exact (Basis.span (b.linearIndependent.comp Subtype.val Subtype.val_injective)).map
    (P.quotientEquivOfIsCompl Q hPQ).symm

@[simp]
theorem basisQuotientSpanComplement_apply (b : Basis ι K M) (P : Submodule K M) (s : Set ι)
    (hP : P = Submodule.span K (b '' s)) (i : {i // i ∉ s}) :
    basisQuotientSpanComplement b P s hP i = P.mkQ (b i.1) := by
  rw [basisQuotientSpanComplement, Basis.map_apply, Basis.span_apply]
  rfl

end QtSelection.Geometry.Polygraph
