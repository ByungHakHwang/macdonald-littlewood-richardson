import QtSelection.Geometry.Polygraph.SeparatedBaseChange

/-!
# Partial separation of the assignment sections

After flat base change, original labels whose vertical differences are units
cannot belong to the same assignment component. A fixed grouping of original
labels therefore gives a product decomposition by their grouped assignments.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

private theorem ideal_isCoprime_iInf_of_forall {S α : Type*} [CommRing S] [Finite α]
    {I : Ideal S} {J : α → Ideal S} (h : ∀ a, IsCoprime I (J a)) : IsCoprime I (⨅ a, J a) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  simpa using Ideal.isCoprime_biInf (s := Finset.univ) (fun a _ ↦ h a)

set_option quotPrecheck false
set_option hygiene false
local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ
local notation "U" => T ⊗[B] A
set_option hygiene true

variable (R : Type*) [CommRing R] (ι κ : Type*) [Finite ι] [Finite κ]

variable (T : Type*) [CommRing T] [Algebra (OrderedRing R ι) T]

local instance scalarExtendedCommRing : CommRing U := Algebra.TensorProduct.instCommRing

variable {γ : Type*} (group : ι → γ)

/-- The sections assigning each additional label to its specified group. -/
abbrev GroupedAssignments (g : κ → γ) := { f : κ → ι // group ∘ f = g }

/-- The ideal of all sections with the specified grouped assignment. -/
def groupedAssignmentIdeal (g : κ → γ) : Ideal U :=
  ⨅ f : GroupedAssignments ι κ group g, RingHom.ker (evaluateSection R ι κ T f.val).toRingHom

theorem pairwise_isCoprime_groupedAssignmentIdeal
    (hSeparated : ∀ ⦃i j : ι⦄, group i ≠ group j →
      IsUnit (algebraMap B T (X (i, true) - X (j, true)))) :
    Pairwise (fun g h ↦ IsCoprime (groupedAssignmentIdeal R ι κ T group g)
      (groupedAssignmentIdeal R ι κ T group h)) := by
  intro g h hgh
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hgh
  unfold groupedAssignmentIdeal
  apply ideal_isCoprime_iInf_of_forall
  intro v
  apply IsCoprime.symm
  apply ideal_isCoprime_iInf_of_forall
  intro u
  apply IsCoprime.symm
  apply isCoprime_sectionKernels_of_verticalDifference_unit R ι κ T u.val v.val j
  apply hSeparated
  have hu : group (u.val j) = g j := congrFun u.property j
  have hv : group (v.val j) = h j := congrFun v.property j
  rw [hu, hv]
  exact hj

variable [Finite γ] [Module.Flat (OrderedRing R ι) T]

/-- When units separate the specified groups of original labels, the
scalar-extended polygraph is the product of the grouped section unions. -/
def groupedBaseChangeEquiv
    (hSeparated : ∀ ⦃i j : ι⦄, group i ≠ group j →
      IsUnit (algebraMap B T (X (i, true) - X (j, true)))) :
    (T ⊗[OrderedRing R ι] CoordinateRing R ι κ) ≃+*
      (∀ g : κ → γ, (T ⊗[OrderedRing R ι] CoordinateRing R ι κ) ⧸
        groupedAssignmentIdeal R ι κ T group g) := by
  let J := groupedAssignmentIdeal R ι κ T group
  let f := RingHom.pi fun g : κ → γ ↦ Ideal.Quotient.mk (J g)
  apply RingEquiv.ofBijective f
  refine ⟨?_, (Ideal.quotientInfToPiQuotient_surj
    (pairwise_isCoprime_groupedAssignmentIdeal R ι κ T group hSeparated)).comp
      (Ideal.Quotient.mk_surjective (I := ⨅ g, J g))⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply baseChangeToSections_injective R ι κ T
  funext v
  let g := group ∘ v
  have hz : Ideal.Quotient.mk (J g) a = 0 := congrFun ha g
  have hm : a ∈ J g := Ideal.Quotient.eq_zero_iff_mem.mp hz
  exact Ideal.mem_iInf.mp hm ⟨v, rfl⟩

end QtSelection.Geometry.Polygraph
