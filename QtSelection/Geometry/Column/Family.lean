import QtSelection.Geometry.RowPolynomial.AtlasCycle

/-!
# The family with ideal `(x - z, y^n)`
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open RowPolynomials QuadraticChart MonomialChart MonomialChart.Atlas MonomialChart.Representable

variable (K : Type u) [Field K] (n : ℕ) (z : K)

/-- The first `n` row polynomials of a single column are all `x - z`. -/
def columnRows : RowPolynomials K n where
  polynomial i := if i < n then Polynomial.X - Polynomial.C z else 1
  monic i := by
    split
    · exact Polynomial.monic_X_sub_C _
    · exact Polynomial.monic_one
  adjacent_dvd i := by
    by_cases h : i + 1 < n
    · simp [h, show i < n by omega]
    · simp [h]
  tail_eq_one i h := by simp [not_lt_of_ge h]

private theorem columnRows_length : (columnRows K n z).length = n := by
  simp [RowPolynomials.length, columnRows]

/-- The column row polynomials give a finite free family of length `n`. -/
def columnFamily : AffineFamily PlaneVar K n :=
  (columnRows K n z).namedFamily (columnRows_length K n z)

/-- A positive column has horizontal equation `x - z`. -/
theorem x_sub_c_mem_columnFamily (hn : 0 < n) :
    MvPolynomial.X PlaneVar.x - MvPolynomial.C z ∈ (columnFamily K n z).ideal := by
  let D := columnRows K n z
  have h : MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z ∈ D.planeIdeal := by
    change (planeEquiv K) (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z) ∈ D.ideal
    rw [map_sub, planeEquiv_X_zero, show (planeEquiv K) (MvPolynomial.C z) =
      Polynomial.C (Polynomial.C z) from (planeEquiv K).commutes z, ← map_sub]
    simpa [RowPolynomials.generator, D, columnRows, hn, Polynomial.monomial_zero_left] using
      D.generator_mem_ideal 0
  have hC : namedPlaneEquiv K (MvPolynomial.C z) = MvPolynomial.C z :=
    (namedPlaneEquiv K).commutes z
  simpa [columnFamily, namedFamily, namedIdeal, D, hC] using
    Ideal.mem_map_of_mem (namedPlaneEquiv K).toRingHom h

/-- The vertical equation of a column is `y^n`. -/
theorem y_pow_mem_columnFamily :
    MvPolynomial.X PlaneVar.y ^ n ∈ (columnFamily K n z).ideal := by
  let D := columnRows K n z
  have h : MvPolynomial.X (1 : Fin 2) ^ n ∈ D.planeIdeal := by
    change (planeEquiv K) (MvPolynomial.X (1 : Fin 2) ^ n) ∈ D.ideal
    rw [map_pow, planeEquiv_X_one]
    simpa [RowPolynomials.generator, D, columnRows, Polynomial.monomial_one_right_eq_X_pow] using
      D.generator_mem_ideal n
  simpa [columnFamily, namedFamily, namedIdeal, D] using
    Ideal.mem_map_of_mem (namedPlaneEquiv K).toRingHom h

/-- The two displayed equations generate the ideal of a positive column. -/
theorem columnFamily_ideal_eq_span (hn : 0 < n) :
    (columnFamily K n z).ideal =
      Ideal.span {MvPolynomial.X PlaneVar.x - MvPolynomial.C z, MvPolynomial.X PlaneVar.y ^ n} := by
  let D := columnRows K n z
  let g := (planeEquiv K).symm.trans (namedPlaneEquiv K)
  let J : Ideal (Plane (R := K)) :=
    Ideal.span {MvPolynomial.X PlaneVar.x - MvPolynomial.C z, MvPolynomial.X PlaneVar.y ^ n}
  have hgX : g (Polynomial.C Polynomial.X) = MvPolynomial.X PlaneVar.x := by
    rw [← planeEquiv_X_zero (R := K)]
    simp only [g, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, namedPlaneEquiv_X_zero]
  have hgY : g Polynomial.X = MvPolynomial.X PlaneVar.y := by
    rw [← planeEquiv_X_one (R := K)]
    simp only [g, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, namedPlaneEquiv_X_one]
  have hgC : g (Polynomial.C (Polynomial.C z)) = MvPolynomial.C z := g.commutes z
  have hFirst : MvPolynomial.X PlaneVar.x - MvPolynomial.C z ∈ J := Ideal.subset_span (by simp)
  have hSecond : MvPolynomial.X PlaneVar.y ^ n ∈ J := Ideal.subset_span (by simp)
  have hMap : (columnFamily K n z).ideal = D.ideal.map g.toRingHom := by
    change D.namedIdeal = D.ideal.map ((namedPlaneEquiv K).toRingHom.comp
      (planeEquiv K).symm.toRingHom)
    rw [namedIdeal, ← Ideal.map_map]
    congr 1
    exact (Ideal.map_symm (planeEquiv K).toRingEquiv).symm
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · change (columnFamily K n z).ideal ≤ J
    rw [hMap, D.ideal_eq_span, Ideal.map_span, Ideal.span_le]
    rintro p ⟨_, ⟨i, rfl⟩, rfl⟩
    change g (D.generator i) ∈ J
    rw [RowPolynomials.generator, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hgY]
    by_cases hi : i < n
    · have h : D.polynomial i = Polynomial.X - Polynomial.C z := by simp [D, columnRows, hi]
      rw [h, map_sub, map_sub, hgX, hgC]
      exact J.mul_mem_right _ hFirst
    · have h : D.polynomial i = 1 := by simp [D, columnRows, hi]
      rw [h, map_one, map_one, one_mul, ← Nat.add_sub_of_le (Nat.le_of_not_gt hi), pow_add]
      exact J.mul_mem_right _ hSecond
  · intro p hp
    rcases hp with rfl | hp
    · exact x_sub_c_mem_columnFamily K n z hn
    · obtain rfl := Set.mem_singleton_iff.mp hp
      exact y_pow_mem_columnFamily K n z

end QtSelection.Geometry.Column
