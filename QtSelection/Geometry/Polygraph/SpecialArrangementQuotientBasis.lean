import QtSelection.Geometry.Polygraph.PartialEliminationQuotientBasis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Quotient bases and generic reducedness

An ideal spanned by a subset of a scalar basis has a quotient with the
remaining basis vectors. The resulting free quotient embeds into its
scalar extension to the fraction field, as used in Haiman's Lemma 4.9.7.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

open Module

variable {V S β : Type*} [CommRing V] [CommRing S] [Algebra V S]

/-- The complementary basis of a quotient by a selected ideal. -/
def basisIdealQuotientComplement (b : Basis β V S) (I : Ideal S) (T : Set β)
    (hI : I.restrictScalars V = Submodule.span V (b '' T)) :
    Basis {i : β // i ∉ T} V (S ⧸ I) :=
  basisQuotientSpanComplement b (I.restrictScalars V) T hI

@[simp]
theorem basisIdealQuotientComplement_apply (b : Basis β V S) (I : Ideal S) (T : Set β)
    (hI : I.restrictScalars V = Submodule.span V (b '' T)) (i : {i : β // i ∉ T}) :
    basisIdealQuotientComplement b I T hI i = Ideal.Quotient.mk I (b i.val) :=
  basisQuotientSpanComplement_apply b _ T hI i

/-- A selected span can be recognized after extension to the fraction
field if its basis vectors already belong to the original submodule. -/
theorem submodule_eq_span_of_fractionBaseChange [IsDomain V]
    (b : Basis β V S) (I : Submodule V S) (T : Set β)
    (hLower : Submodule.span V (b '' T) ≤ I)
    (hGeneric : I.baseChange (FractionRing V) ≤
      Submodule.span (FractionRing V) (b.baseChange (FractionRing V) '' T)) :
    I = Submodule.span V (b '' T) := by
  apply le_antisymm ?_ hLower
  intro x hx
  apply (b.mem_span_image).mpr
  intro i hi
  have ht : ((1 : FractionRing V) ⊗ₜ[V] x) ∈ I.baseChange (FractionRing V) := by
    rw [Submodule.baseChange_eq_span]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  apply ((b.baseChange (FractionRing V)).mem_span_image.mp (hGeneric ht))
  change i ∈ ((b.baseChange (FractionRing V)).repr (1 ⊗ₜ[V] x)).support
  rw [Finsupp.mem_support_iff, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  simpa only [map_zero] using
    (IsFractionRing.injective V (FractionRing V)).ne (Finsupp.mem_support_iff.mp hi)

end QtSelection.Geometry.Polygraph
