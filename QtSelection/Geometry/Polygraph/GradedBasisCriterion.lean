import QtSelection.Geometry.Polygraph.GradedProduct
import QtSelection.Geometry.Polygraph.SectionDegreeSpan
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The horizontal degree count for a polygraph basis
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

private theorem linearIndependent_of_independent_projections
    {R F M ι : Type*} [CommRing R] [CommRing F] [AddCommGroup M] [Module R M]
    (c : R →+* F) (hc : Function.Injective c)
    (P : ℕ → Type*) [∀ d, AddCommGroup (P d)] [∀ d, Module F (P d)]
    (project : ∀ d, M →+ P d) (map_smul_project : ∀ d r a, project d (r • a) = c r • project d a)
    (b : ι → M) (degree : ι → ℕ)
    (offDegree : ∀ d i, d ≠ degree i → project d (b i) = 0)
    (hI : ∀ d, LinearIndependent F (fun i : {i : ι // degree i = d} ↦ project d (b i.val))) :
    LinearIndependent R b := by
  classical
  rw [linearIndependent_iff']
  intro s a hsum i hi
  let d := degree i
  have hproj := congrArg (project d) hsum
  simp only [map_sum, map_zero, map_smul_project] at hproj
  have hsum' : ∑ j ∈ s.subtype (fun j ↦ degree j = d),
      c (a j.val) • project d (b j.val) = 0 := by
    rw [Finset.sum_subtype_eq_sum_filter (fun j : ι ↦ c (a j) • project d (b j)), Finset.sum_filter]
    calc
      _ = ∑ j ∈ s, c (a j) • project d (b j) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : degree j = d
        · rw [ite_eq_left hj]
        · rw [ite_eq_right hj, offDegree d j (Ne.symm hj), smul_zero]
      _ = 0 := hproj
  have h := (linearIndependent_iff'.mp (hI d)) _ _ hsum' ⟨i, rfl⟩ (Finset.mem_subtype.mpr hi)
  exact hc (h.trans (map_zero c).symm)

variable (K : Type*) [Field K] (ι κ : Type*)

local notation "V" => VerticalRing K ι
local notation "F" => FractionRing V
local notation "A" => CoordinateRing K ι κ

variable {β : Type*}

/-- The section evaluation of generators having horizontal degree `d`. -/
def degreeGenerators (b : β → A) (degree : β → ℕ) (d : ℕ)
    (i : {i : β // degree i = d}) : SectionDegree K ι κ d :=
  sectionDegreeProjection K ι κ d (b i.val)

variable [Fintype ι] [Fintype κ]

theorem span_degreeGenerators_eq_top (b : β → A) (degree : β → ℕ) (d : ℕ)
    (hs : Submodule.span V (Set.range b) = (⊤ : Submodule V A))
    (hb : ∀ i, horizontalComponent K ι κ (degree i) (b i) = b i) :
    Submodule.span F (Set.range (degreeGenerators K ι κ b degree d)) = ⊤ := by
  classical
  apply top_unique
  rw [← span_sectionDegreeProjection_eq_top K ι κ d]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  have ha : a ∈ Submodule.span V (Set.range b) := by rw [hs]; trivial
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := b)).mp ha
  simp only [Finsupp.sum, map_sum, sectionDegreeProjection_smul]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  by_cases hi : degree i = d
  · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  · rw [sectionDegreeProjection_eq_zero_of_other_degree K ι κ d (degree i) (b i) (hb i) (Ne.symm hi)]
    exact Submodule.zero_mem _

private theorem degreeGenerators_linearIndependent (b : β → A) (degree : β → ℕ) (d : ℕ)
    (hs : Submodule.span V (Set.range b) = (⊤ : Submodule V A))
    (hb : ∀ i, horizontalComponent K ι κ (degree i) (b i) = b i)
    (hfinite : Finite {i : β // degree i = d})
    (hcard : Nat.card {i : β // degree i = d} =
      Fintype.card ι ^ Fintype.card κ * (Fintype.card ι).multichoose d) :
    LinearIndependent F (degreeGenerators K ι κ b degree d) := by
  let : Finite {i : β // degree i = d} := hfinite
  let : Fintype {i : β // degree i = d} := Fintype.ofFinite _
  have ht : Fintype.card {i : β // degree i = d} = Module.finrank F (SectionDegree K ι κ d) :=
    Nat.card_eq_fintype_card.symm.trans (hcard.trans (sectionDegree_finrank K ι κ d).symm)
  exact linearIndependent_of_top_le_span_of_card_eq_finrank
    (span_degreeGenerators_eq_top K ι κ b degree d hs hb).ge ht

/-- Homogeneous generators with the correct horizontal degree count are linearly independent
over the polynomial ring of vertical coefficients. -/
theorem linearIndependent_of_spans_of_degreeCount (b : β → A) (degree : β → ℕ)
    (hs : Submodule.span V (Set.range b) = (⊤ : Submodule V A))
    (hb : ∀ i, horizontalComponent K ι κ (degree i) (b i) = b i)
    (hfinite : ∀ d, Finite {i : β // degree i = d})
    (hcard : ∀ d, Nat.card {i : β // degree i = d} =
      Fintype.card ι ^ Fintype.card κ * (Fintype.card ι).multichoose d) :
    LinearIndependent V b := by
  have hI (d : ℕ) : LinearIndependent F
      (fun i : {i : β // degree i = d} ↦ sectionDegreeProjection K ι κ d (b i.val)) :=
    degreeGenerators_linearIndependent K ι κ b degree d hs hb (hfinite d) (hcard d)
  let H (d) := SectionDegree K ι κ d
  let project (d : ℕ) : A →+ H d := sectionDegreeProjection K ι κ d
  have hproj (d) (r : V) (x : A) :
      project d (r • x) = algebraMap V F r • project d x :=
    sectionDegreeProjection_smul K ι κ d r x
  have hoff (d i) (hi : d ≠ degree i) : project d (b i) = 0 :=
    sectionDegreeProjection_eq_zero_of_other_degree K ι κ d (degree i) (b i) (hb i) hi
  exact @linearIndependent_of_independent_projections V F A β inferInstance inferInstance
    inferInstance inferInstance (algebraMap V F) (IsFractionRing.injective V F) H
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) project hproj b degree hoff hI

/-- Haiman's basis criterion from the vertical-origin span and the generic horizontal
degree enumerator. -/
def basisOfOriginSpanAndDegreeCount (b : β → A) (degree : β → ℕ)
    (verticalDegree : β → ℕ)
    (hvertical : ∀ i, verticalComponent K ι κ (verticalDegree i) (b i) = b i)
    (horigin : Submodule.span K (Set.range fun i ↦ Ideal.Quotient.mk
      (verticalZeroIdeal K ι κ) (b i)) = ⊤)
    (hhorizontal : ∀ i, horizontalComponent K ι κ (degree i) (b i) = b i)
    (hfinite : ∀ d, Finite {i : β // degree i = d})
    (hcard : ∀ d, Nat.card {i : β // degree i = d} =
      Fintype.card ι ^ Fintype.card κ * (Fintype.card ι).multichoose d) :
    Module.Basis β V A :=
  let hs : Submodule.span V (Set.range b) = (⊤ : Submodule V A) :=
    verticalSpan_eq_top_of_spans_origin K ι κ b verticalDegree hvertical horigin
  Module.Basis.mk (linearIndependent_of_spans_of_degreeCount K ι κ b degree hs hhorizontal hfinite hcard)
    hs.ge

end QtSelection.Geometry.Polygraph
