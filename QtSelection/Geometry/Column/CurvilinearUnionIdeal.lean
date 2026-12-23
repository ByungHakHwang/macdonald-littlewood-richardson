import QtSelection.Geometry.Column.CurvilinearPlaneIdeal

/-!
# Disjoint union in a common curvilinear column chart
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Geometry.Column

open QuadraticChart

variable {R : Type*} [CommRing R]

/-- The horizontal polynomial can be reduced modulo the vertical relation
without changing the plane ideal. -/
theorem curvilinearPlaneIdeal_modByMonic (a P : R[X]) :
    curvilinearPlaneIdeal (a %ₘ P) P = curvilinearPlaneIdeal a P := by
  let I : Ideal R[X] := Ideal.span {P}
  let q := Ideal.Quotient.mkₐ R I
  have h₀ : q (a %ₘ P) = q a := by
    have h := congrArg q (Polynomial.modByMonic_add_div a P)
    have hP : q P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simpa only [map_add, map_mul, hP, zero_mul, add_zero] using h
  have hq : q.comp (planeHorizontalSubstitution (a %ₘ P)) = q.comp (planeHorizontalSubstitution a) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v <;> simp [planeHorizontalSubstitution, h₀]
  ext f
  rw [mem_curvilinearPlaneIdeal_iff, mem_curvilinearPlaneIdeal_iff, ← Ideal.mem_span_singleton,
    ← Ideal.mem_span_singleton]
  have h := DFunLike.congr_fun hq f
  change planeHorizontalSubstitution (a %ₘ P) f ∈ I ↔ planeHorizontalSubstitution a f ∈ I
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  exact iff_of_eq (congrArg (· = (0 : R[X] ⧸ I)) h)

/-- Coprime vertical relations make the two embedded plane families disjoint. -/
theorem curvilinearPlaneIdeal_isCoprime (a b P Q : R[X]) (h : IsCoprime P Q) :
    IsCoprime (curvilinearPlaneIdeal a P) (curvilinearPlaneIdeal b Q) := by
  have hMap : IsCoprime (planeVerticalPolynomial P) (planeVerticalPolynomial Q) :=
    h.map (planeVerticalPolynomial (R := R)).toRingHom
  have hc := (Ideal.isCoprime_span_singleton_iff (planeVerticalPolynomial P)
    (planeVerticalPolynomial Q)).mpr hMap
  rw [Ideal.isCoprime_iff_codisjoint, codisjoint_iff] at hc ⊢
  apply top_unique
  refine hc.ge.trans (sup_le_sup ?_ ?_)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (by simp)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (by simp)

/-- The disjoint union of the two families has the product relation and
the common horizontal polynomial. -/
theorem curvilinearPlaneIdeal_inf_eq (a P Q : R[X]) (h : IsCoprime P Q) :
    curvilinearPlaneIdeal (a %ₘ P) P ⊓ curvilinearPlaneIdeal (a %ₘ Q) Q =
      curvilinearPlaneIdeal a (P * Q) := by
  rw [curvilinearPlaneIdeal_modByMonic, curvilinearPlaneIdeal_modByMonic]
  ext f
  change (f ∈ curvilinearPlaneIdeal a P ∧ f ∈ curvilinearPlaneIdeal a Q) ↔ _
  simp only [mem_curvilinearPlaneIdeal_iff]
  constructor
  · exact fun hf ↦ h.mul_dvd hf.1 hf.2
  · intro hf
    exact ⟨(dvd_mul_right P Q).trans hf, (dvd_mul_left Q P).trans hf⟩

end QtSelection.Geometry.Column
