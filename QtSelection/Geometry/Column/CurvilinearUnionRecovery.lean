import QtSelection.Geometry.Column.CurvilinearUnionIdeal

/-!
# Recovering the coefficients from a disjoint curvilinear union
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Geometry.Column

open QuadraticChart

variable {R : Type*} [CommRing R]

private theorem horizontalSubstitution_vertical (b p : R[X]) :
    planeHorizontalSubstitution b (planeVerticalPolynomial p) = p := by
  have h : (planeHorizontalSubstitution b).comp (planeVerticalPolynomial (R := R)) = AlgHom.id R R[X] := by
    apply Polynomial.algHom_ext
    simp [planeVerticalPolynomial, planeHorizontalSubstitution]
  exact DFunLike.congr_fun h p

private theorem horizontalSubstitution_relation (a b : R[X]) :
    planeHorizontalSubstitution b (MvPolynomial.X PlaneVar.x - planeVerticalPolynomial a) = b - a := by
  rw [map_sub, horizontalSubstitution_vertical]
  exact congrArg (· - a) (MvPolynomial.aeval_X ..)

/-- Containment of two column-chart ideals is equivalent to divisibility of
their vertical relations and agreement of the horizontal polynomials. -/
theorem curvilinearPlaneIdeal_le_iff (a b P Q : R[X]) :
    curvilinearPlaneIdeal a P ≤ curvilinearPlaneIdeal b Q ↔ Q ∣ P ∧ Q ∣ b - a := by
  constructor
  · intro h
    have hV := h (Ideal.subset_span (by simp) : planeVerticalPolynomial P ∈ curvilinearPlaneIdeal a P)
    have hH := h (Ideal.subset_span (by simp) :
      MvPolynomial.X PlaneVar.x - planeVerticalPolynomial a ∈ curvilinearPlaneIdeal a P)
    rw [mem_curvilinearPlaneIdeal_iff, horizontalSubstitution_vertical] at hV
    rw [mem_curvilinearPlaneIdeal_iff, horizontalSubstitution_relation] at hH
    exact ⟨hV, hH⟩
  · rintro ⟨hV, hH⟩
    apply Ideal.span_le.mpr
    intro f hf
    rcases hf with rfl | hf
    · apply (mem_curvilinearPlaneIdeal_iff b Q _).mpr
      rwa [horizontalSubstitution_relation]
    · obtain rfl := Set.mem_singleton_iff.mp hf
      apply (mem_curvilinearPlaneIdeal_iff b Q _).mpr
      rwa [horizontalSubstitution_vertical]

private theorem map_curvilinearPlaneIdeal_of_dvd_sub (a b P : R[X]) (h : P ∣ b - a) :
    (curvilinearPlaneIdeal a P).map (planeHorizontalSubstitution b).toRingHom = Ideal.span {P} := by
  rw [curvilinearPlaneIdeal, Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    rcases hf with rfl | hf
    · rw [show (planeHorizontalSubstitution b).toRingHom _ = b - a from horizontalSubstitution_relation a b]
      exact Ideal.mem_span_singleton.mpr h
    · obtain rfl := Set.mem_singleton_iff.mp hf
      rw [show (planeHorizontalSubstitution b).toRingHom _ = P from horizontalSubstitution_vertical b P]
      exact Ideal.subset_span (by simp)
  · rw [Ideal.span_singleton_le_iff_mem]
    apply Ideal.subset_span
    exact ⟨planeVerticalPolynomial P, by simp, horizontalSubstitution_vertical b P⟩

/-- From the actual disjoint union ideal one recovers the expected monic
product and the two monic remainders. -/
theorem curvilinearPolynomials_of_disjointUnion [Nontrivial R]
    (a₁ a₂ a₃ P₁ P₂ P₃ : R[X]) (h₁ : P₁.Monic) (h₂ : P₂.Monic) (h₃ : P₃.Monic)
    (hDeg : P₃.natDegree = P₁.natDegree + P₂.natDegree)
    (hA₁ : a₁.degree < P₁.degree) (hA₂ : a₂.degree < P₂.degree)
    (hCop : IsCoprime (curvilinearPlaneIdeal a₁ P₁) (curvilinearPlaneIdeal a₂ P₂))
    (hUnion : curvilinearPlaneIdeal a₃ P₃ = curvilinearPlaneIdeal a₁ P₁ ⊓ curvilinearPlaneIdeal a₂ P₂) :
    P₃ = P₁ * P₂ ∧ a₁ = a₃ %ₘ P₁ ∧ a₂ = a₃ %ₘ P₂ := by
  obtain ⟨hP₁, ha₁⟩ := (curvilinearPlaneIdeal_le_iff a₃ a₁ P₃ P₁).mp (hUnion.le.trans inf_le_left)
  obtain ⟨hP₂, ha₂⟩ := (curvilinearPlaneIdeal_le_iff a₃ a₂ P₃ P₂).mp (hUnion.le.trans inf_le_right)
  have ha₁' : P₁ ∣ a₃ - a₁ := by rw [← neg_sub]; exact dvd_neg.mpr ha₁
  have ha₂' : P₂ ∣ a₃ - a₂ := by rw [← neg_sub]; exact dvd_neg.mpr ha₂
  have hP₁₂ : IsCoprime P₁ P₂ := by
    rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_codisjoint, codisjoint_iff]
    rw [Ideal.isCoprime_iff_codisjoint, codisjoint_iff] at hCop
    have h := congrArg (Ideal.map (planeHorizontalSubstitution a₃).toRingHom) hCop
    rwa [Ideal.map_sup, map_curvilinearPlaneIdeal_of_dvd_sub _ _ _ ha₁',
      map_curvilinearPlaneIdeal_of_dvd_sub _ _ _ ha₂', Ideal.map_top] at h
  refine ⟨Polynomial.eq_of_monic_of_dvd_of_natDegree_le (h₁.mul h₂) h₃
    (hP₁₂.mul_dvd hP₁ hP₂) (by rw [h₁.natDegree_mul h₂, hDeg]), ?_, ?_⟩
  · exact ((Polynomial.modByMonic_eq_of_dvd_sub h₁ ha₁').trans
      ((Polynomial.modByMonic_eq_self_iff h₁).mpr hA₁)).symm
  · exact ((Polynomial.modByMonic_eq_of_dvd_sub h₂ ha₂').trans
      ((Polynomial.modByMonic_eq_self_iff h₂).mpr hA₂)).symm

end QtSelection.Geometry.Column
