import QtSelection.LR.Horn.Spectra.SchubertTrace

/-!
# Uniqueness at equality in the spectral incidence bound

Equality in a lower Rayleigh bound forces the vector to be supported
at the eigenvalues attaining the bound. At an equality of the three
spectral sums, this rigidity applies to every vector of the basis
adapted to the output flag.
-/

noncomputable section

open scoped InnerProductSpace

namespace QtSelection.LR.Horn

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}

/-- A vector attaining a lower Rayleigh bound uses only the selected
eigenvalues at which that bound is attained. -/
theorem mem_spectralSubspace_filter_of_quadForm_eq_lower_bound
    (hA : A.IsHermitian) {s : Finset (Fin n)} {x : EuclideanSpace ℂ (Fin n)}
    (hx : x ∈ spectralSubspace hA s) {c : ℝ} (hc : ∀ i ∈ s, c ≤ sortedSpectrum hA i)
    (hEq : quadForm A x = c * ‖x‖ ^ 2) :
    x ∈ spectralSubspace hA (s.filter fun i ↦ sortedSpectrum hA i = c) := by
  classical
  let e := sortedEigenbasis hA
  have hSupport : (↑(e.toBasis.repr x).support : Set (Fin n)) ⊆ s :=
    e.toBasis.mem_span_image.mp hx
  have hNorm : ‖x‖ ^ 2 = ∑ i, ‖e.repr x i‖ ^ 2 := by
    rw [← e.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  have hSum : (∑ i, (sortedSpectrum hA i - c) * ‖e.repr x i‖ ^ 2) = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← quadForm_eq_sum_sortedSpectrum hA, ← Finset.mul_sum,
      ← hNorm, hEq, sub_self]
  have hNonneg (i : Fin n) : 0 ≤ (sortedSpectrum hA i - c) * ‖e.repr x i‖ ^ 2 := by
    by_cases hi : i ∈ s
    · exact mul_nonneg (sub_nonneg.mpr (hc i hi)) (sq_nonneg _)
    · have hZero : e.toBasis.repr x i = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hi (hSupport h)
      change e.repr x i = 0 at hZero
      simp [hZero]
  apply e.toBasis.mem_span_image.mpr
  intro i hi
  have hi' := hSupport hi
  have hTerm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hNonneg i)).mp hSum i
    (Finset.mem_univ i)
  have hn : e.toBasis.repr x i ≠ 0 := Finsupp.mem_support_iff.mp hi
  change e.repr x i ≠ 0 at hn
  exact Finset.mem_filter.mpr ⟨hi', sub_eq_zero.mp
    ((mul_eq_zero.mp hTerm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)))⟩

end QtSelection.LR.Horn
