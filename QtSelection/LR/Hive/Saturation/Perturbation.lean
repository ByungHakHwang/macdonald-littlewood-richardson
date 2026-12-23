import QtSelection.LR.Cone
import QtSelection.LR.Hive.Saturation.Compact

/-!
# Increasing a set of interior hive vertices

The finite constraint test for the increasable sets in Buch's proof of the
saturation theorem. For a positive step in an interior indicator direction,
only the rhombi that are tight at the original hive impose conditions.
-/

namespace QtSelection.LR.Hive.Saturation

open Cone

private theorem exists_pos_add_smul_mem_halfspaceCone_iff
    {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Finite ι]
    (A : ι → E →ₗ[ℝ] ℝ) {x : E} (hx : x ∈ halfspaceCone A) (v : E) :
    (∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ halfspaceCone A) ↔
      ∀ i, A i x = 0 → 0 ≤ A i v := by
  constructor
  · rintro ⟨ε, hε, hStep⟩ i hi
    have h := hStep i
    rw [map_add, hi, zero_add, map_smul, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h hε
  · intro h
    let Apos : {i // 0 < A i x} → E →ₗ[ℝ] ℝ := fun i ↦ A i.1
    have hxPos : x ∈ halfspaceCone Apos := fun i ↦ i.2.le
    have hv : v ∈ (activeKernel Apos x : Set E) := by
      intro i hi
      exact (i.2.ne' hi).elim
    rw [← twoSidedDirections_halfspaceCone Apos hxPos] at hv
    obtain ⟨ε, hε, hPlus, _⟩ := hv
    refine ⟨ε, hε, fun i ↦ ?_⟩
    rcases (hx i).eq_or_lt with hi | hi
    · rw [map_add, hi.symm, zero_add, map_smul, smul_eq_mul]
      exact mul_nonneg hε.le (h i hi.symm)
    · exact hPlus ⟨i, hi⟩

variable {n : ℕ}

/-- A rhombus index of one of the three orientations. -/
abbrev RhombusIndex (n : ℕ) := UpperWindow n ⊕ (UpperWindow n ⊕ AcrossWindow n)

/-- The slack of a unit rhombus, with the values at its obtuse corners positive. -/
def rhombusSlack : RhombusIndex n → (Vertex n → ℝ) →ₗ[ℝ] ℝ
  | .inl p => hiveConstraint n (.inr (.inl p))
  | .inr (.inl p) => hiveConstraint n (.inr (.inr (.inl p)))
  | .inr (.inr p) => hiveConstraint n (.inr (.inr (.inr (.inl p))))

theorem rhombusConcave_iff_nonneg_rhombusSlack (f : Vertex n → ℝ) :
    RhombusConcave f ↔ ∀ r, 0 ≤ rhombusSlack r f := by
  constructor
  · rintro ⟨hd, hv, hh⟩ (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
    · exact sub_nonneg.mpr (hd j i hji i.isLt)
    · exact sub_nonneg.mpr (hv j i hji i.isLt)
    · exact sub_nonneg.mpr (hh j i hji hin)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j i hji hin
      exact sub_nonneg.mp (h (.inl ⟨(⟨j, by omega⟩, ⟨i, hin⟩), hji⟩))
    · intro j i hji hin
      exact sub_nonneg.mp (h (.inr (.inl ⟨(⟨j, by omega⟩, ⟨i, hin⟩), hji⟩)))
    · intro j i hji hin
      exact sub_nonneg.mp (h (.inr (.inr ⟨Vertex.chart n j i hji (by omega), hin⟩)))

/-- A positive step in a direction preserving the normalizing vertex and
the boundary is feasible if and only if every tight rhombus has nonnegative
slack on that direction. -/
theorem exists_positiveStep_iff (h : Hive n ℝ) (v : Vertex n → ℝ)
    (hOrigin : v (Vertex.origin n) = 0) (hBoundary : boundaryLinearMap n v = 0) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ g : Fibre (boundary h), g.val.val = h.val + ε • v) ↔
      ∀ r, rhombusSlack r h.val = 0 → 0 ≤ rhombusSlack r v := by
  have hFeasible : h.val ∈ halfspaceCone rhombusSlack :=
    (rhombusConcave_iff_nonneg_rhombusSlack _).mp h.rhombusConcave
  rw [← exists_pos_add_smul_mem_halfspaceCone_iff rhombusSlack hFeasible]
  constructor
  · rintro ⟨ε, hε, g, hg⟩
    refine ⟨ε, hε, ?_⟩
    rw [← hg]
    exact (rhombusConcave_iff_nonneg_rhombusSlack _).mp g.val.rhombusConcave
  · rintro ⟨ε, hε, hStep⟩
    have hZero : (h.val + ε • v) (Vertex.origin n) = 0 := by
      simp [hOrigin]
    let g : Hive n ℝ := ⟨h.val + ε • v, hZero,
      (rhombusConcave_iff_nonneg_rhombusSlack _).mpr hStep⟩
    have hBg : boundary g = boundary h := by
      change boundaryLinearMap n (h.val + ε • v) = boundaryLinearMap n h.val
      rw [map_add, map_smul, hBoundary, smul_zero, add_zero]
    exact ⟨ε, hε, ⟨g, hBg⟩, rfl⟩

/-- The vertices strictly off all three boundary sides. -/
def IsInterior (p : Vertex n) : Prop :=
  p.val.1 ≠ 0 ∧ p.val.1 < p.val.2 ∧ p.val.2 ≠ Fin.last n

/-- Increase each vertex in `S` by the same amount. -/
noncomputable def vertexIndicator (S : Finset (Vertex n)) : Vertex n → ℝ := fun p ↦
  if p ∈ S then 1 else 0

theorem vertexIndicator_left (S : Finset (Vertex n)) (hS : ∀ p ∈ S, IsInterior p)
    (i : Fin (n + 1)) : vertexIndicator S (Vertex.left n i) = 0 := by
  exact ite_eq_right fun hi ↦ (hS _ hi).1 rfl

theorem vertexIndicator_right (S : Finset (Vertex n)) (hS : ∀ p ∈ S, IsInterior p)
    (i : Fin (n + 1)) : vertexIndicator S (Vertex.right n i) = 0 := by
  exact ite_eq_right fun hi ↦ (hS _ hi).2.2 rfl

theorem vertexIndicator_diagonal (S : Finset (Vertex n)) (hS : ∀ p ∈ S, IsInterior p)
    (i : Fin (n + 1)) : vertexIndicator S (Vertex.diagonal n i) = 0 := by
  exact ite_eq_right fun hi ↦ (lt_irrefl i) (hS _ hi).2.1

theorem boundaryLinearMap_vertexIndicator (S : Finset (Vertex n)) (hS : ∀ p ∈ S, IsInterior p) :
    boundaryLinearMap n (vertexIndicator S) = 0 := by
  ext i <;>
    simp [boundaryLinearMap, boundaryMap, vertexIndicator_left S hS,
      vertexIndicator_right S hS, vertexIndicator_diagonal S hS]

/-- A nonempty set of interior vertices is increasable if a common positive
increment of all its labels stays in the same hive boundary fibre. -/
def Increasable (h : Hive n ℝ) (S : Finset (Vertex n)) : Prop :=
  S.Nonempty ∧ (∀ p ∈ S, IsInterior p) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ g : Fibre (boundary h), g.val.val = h.val + ε • vertexIndicator S

/-- Increasability is determined by the indicator slack on the tight rhombi. -/
theorem increasable_iff_tight_rhombi (h : Hive n ℝ) (S : Finset (Vertex n)) :
    Increasable h S ↔ S.Nonempty ∧ (∀ p ∈ S, IsInterior p) ∧
      ∀ r, rhombusSlack r h.val = 0 → 0 ≤ rhombusSlack r (vertexIndicator S) := by
  have hStep (hS : ∀ p ∈ S, IsInterior p) :=
    exists_positiveStep_iff h (vertexIndicator S) (vertexIndicator_left S hS 0)
      (boundaryLinearMap_vertexIndicator S hS)
  exact and_congr_right fun _ ↦ ⟨fun ⟨hs, h⟩ ↦ ⟨hs, (hStep hs).mp h⟩,
    fun ⟨hs, h⟩ ↦ ⟨hs, (hStep hs).mpr h⟩⟩

/-- The weighted sum of the labels of a hive. -/
noncomputable def vertexFunctional (w : Vertex n → ℝ) : (Vertex n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ p : Vertex n, (w p) • LinearMap.proj p

@[simp] theorem vertexFunctional_apply (w f : Vertex n → ℝ) :
    vertexFunctional w f = ∑ p, w p * f p := by
  simp [vertexFunctional]

theorem continuous_vertexFunctional (w : Vertex n → ℝ) : Continuous (vertexFunctional w) := by
  change Continuous (fun f ↦ vertexFunctional w f)
  rw [show (fun f ↦ vertexFunctional w f) = (fun f ↦ ∑ p, w p * f p) from
    funext (vertexFunctional_apply w)]
  exact continuous_finsetSum _ (fun p _ ↦ continuous_const.mul (continuous_apply p))

theorem vertexFunctional_vertexIndicator (w : Vertex n → ℝ) (S : Finset (Vertex n)) :
    vertexFunctional w (vertexIndicator S) = ∑ p ∈ S, w p := by
  simp [vertexFunctional, vertexIndicator, mul_ite]

/-- A maximizer of a functional with positive interior weights has no
increasable subset. Boundary weights can be arbitrary. -/
theorem not_increasable_of_maximal_vertexFunctional (h : Hive n ℝ) (w : Vertex n → ℝ)
    (hw : ∀ p, IsInterior p → 0 < w p)
    (hMax : ∀ g : Fibre (boundary h), vertexFunctional w g.val.val ≤ vertexFunctional w h.val)
    (S : Finset (Vertex n)) : ¬ Increasable h S := by
  rintro ⟨hne, hInt, ε, hε, g, hg⟩
  have hPos : 0 < vertexFunctional w (vertexIndicator S) := by
    rw [vertexFunctional_vertexIndicator]
    exact Finset.sum_pos (fun p hp ↦ hw p (hInt p hp)) hne
  have h := hMax g
  rw [hg, map_add, map_smul, smul_eq_mul] at h
  exact (not_le_of_gt (lt_add_of_pos_right _ (mul_pos hε hPos))) h

end QtSelection.LR.Hive.Saturation
