module

public import QtSelection.Algebra.GradedFreeCover

/-!
# Shifted free covers respecting vanishing in small degrees
-/

public section

open DirectSum

namespace QtSelection.Algebra

variable {R : Type*} [CommRing R]

/-- If all basis shifts are at least `lower`, each free component of degree
smaller than `lower` vanishes. -/
theorem shiftedFreeGrade_eq_bot_of_lt {ι : Type*} (ringGrade : ℕ → AddSubmonoid R)
    (shift : ι → ℕ) {lower d : ℕ} (hShift : ∀ i, lower ≤ shift i) (hd : d < lower) :
    shiftedFreeGrade ringGrade shift d = ⊥ := by
  ext x
  rw [mem_shiftedFreeGrade, AddSubmonoid.mem_bot]
  constructor
  · intro hx
    funext i
    change x i = 0
    have hi : ¬ shift i ≤ d := by have := hShift i; omega
    simpa only [ite_eq_right hi, AddSubmonoid.mem_bot] using hx i
  · rintro rfl i
    exact zero_mem _

variable {M : Type*} [AddCommGroup M] [Module R M]
variable (moduleGrade : ℕ → AddSubmonoid M) [Decomposition moduleGrade] [Module.Finite R M]

/-- A finite graded module vanishing below `lower` has homogeneous
generators with all degrees at least `lower`. -/
theorem exists_homogeneousGenerators_of_vanishes_below (lower : ℕ)
    (hzero : ∀ d < lower, ∀ x ∈ moduleGrade d, x = 0) :
    ∃ (k : ℕ) (shift : Fin k → ℕ) (g : Fin k → M),
      Submodule.span R (Set.range g) = ⊤ ∧ (∀ i, g i ∈ moduleGrade (shift i)) ∧
        ∀ i, lower ≤ shift i := by
  obtain ⟨k, shift, g, hspan, hgrade⟩ := exists_homogeneousGenerators (R := R) moduleGrade
  refine ⟨k, fun i ↦ max lower (shift i), g, hspan, ?_, fun _ ↦ le_max_left _ _⟩
  intro i
  change g i ∈ moduleGrade (max lower (shift i))
  by_cases hi : lower ≤ shift i
  · rw [max_eq_right hi]
    exact hgrade i
  · rw [hzero (shift i) (lt_of_not_ge hi) (g i) (hgrade i)]
    exact zero_mem _

/-- Vanishing below a degree permits a graded free cover with no basis
vectors below that degree. -/
theorem exists_shiftedFreeCover_of_vanishes_below (ringGrade : ℕ → AddSubmonoid R)
    [SetLike.GradedSMul ringGrade moduleGrade] (lower : ℕ)
    (hzero : ∀ d < lower, ∀ x ∈ moduleGrade d, x = 0) :
    ∃ (k : ℕ) (shift : Fin k → ℕ) (f : (Fin k → R) →ₗ[R] M), Function.Surjective f ∧
      (∀ d x, x ∈ shiftedFreeGrade ringGrade shift d → f x ∈ moduleGrade d) ∧
      ∀ i, lower ≤ shift i := by
  obtain ⟨k, shift, g, hspan, hgrade, hShift⟩ :=
    exists_homogeneousGenerators_of_vanishes_below (R := R) moduleGrade lower hzero
  exact ⟨k, shift, homogeneousFreeMap g, LinearMap.range_eq_top.mp ((range_homogeneousFreeMap g).trans hspan),
    fun _ _ hx ↦ homogeneousFreeMap_mem ringGrade moduleGrade shift g hgrade hx, hShift⟩

end QtSelection.Algebra
