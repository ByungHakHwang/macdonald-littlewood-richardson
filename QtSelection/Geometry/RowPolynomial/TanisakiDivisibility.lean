import QtSelection.Geometry.RowPolynomial.UniversalParticle

/-!
# Divisibility of a selected labelled polynomial by the row tail

Applying universal particle divisibility to the empty diagram bounds the
product on the unselected labels by the product of the first rows. The
actual ordered cycle identity and monic cancellation give the complementary
divisibility by the tail. A monomial specialization yields the elementary
symmetric coefficient bounds.
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Geometry.RowPolynomials

open MvPolynomial Polynomial MonomialChart MonomialChart.Atlas MonomialChart.Representable
open CycleForm (pencilSpecialization)

universe u

private theorem prod_betaNumber_bot {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    (∏ i : Fin m, f ((⊥ : YoungDiagram).betaNumber m i.val)) = ∏ i ∈ Finset.range m, f i := by
  simp only [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_bot, zero_add]
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ f (m - 1 - j)), Finset.prod_range_reflect]

private theorem rowProduct_prefix_mul_tail {R : Type*} [CommRing R] {height : ℕ}
    (rows : RowPolynomials R height) (k : ℕ) :
    rows.rowProduct (Finset.range k) * rows.rowProduct (Finset.Ico k height) =
      rows.rowProduct (Finset.range height) := by
  unfold rowProduct
  by_cases hk : k ≤ height
  · exact Finset.prod_range_mul_prod_Ico _ hk
  · have hEmpty : Finset.Ico k height = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge hk)
    rw [hEmpty, Finset.prod_empty, mul_one]
    symm
    apply Finset.prod_subset (Finset.range_mono (le_of_not_ge hk))
    intro i _ hi
    exact rows.tail_eq_one i (Nat.le_of_not_gt (fun h ↦ hi (Finset.mem_range.mpr h)))

private theorem horizontalProjection_map_natural {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) :
    (pencilSpecialization (0 : A)).comp (MvPolynomial.map f) =
      f.comp (pencilSpecialization (0 : R)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [pencilSpecialization]
  · intro b
    cases b <;> simp [pencilSpecialization]

private theorem point_cycleForm_eq_rows {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
    {height n : ℕ} (rows : RowPolynomials R height) (D : FerrersIndex.{u} n)
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
    (hI : (homEquivChartIdeal f).val = rows.namedIdeal) :
    (pointOfHom f).cycleForm = rows.chartCycleForm := by
  let P := pointOfHom f
  let e := Ideal.quotientEquivAlg rows.planeIdeal P.toOperators.ideal (namedPlaneEquiv R) hI
  let x := Ideal.Quotient.mk rows.planeIdeal (MvPolynomial.X (0 : Fin 2))
  let y := Ideal.Quotient.mk rows.planeIdeal (MvPolynomial.X (1 : Fin 2))
  have hx : e x = Ideal.Quotient.mk P.toOperators.ideal (MvPolynomial.X .x) := by
    change Ideal.Quotient.mk P.toOperators.ideal (namedPlaneEquiv R (MvPolynomial.X 0)) = _
    rw [namedPlaneEquiv_X_zero]
  have hy : e y = Ideal.Quotient.mk P.toOperators.ideal (MvPolynomial.X .y) := by
    change Ideal.Quotient.mk P.toOperators.ideal (namedPlaneEquiv R (MvPolynomial.X 1)) = _
    rw [namedPlaneEquiv_X_one]
  change P.cycleForm = rows.chartCycleForm
  rw [P.cycleForm_eq_quotient, ← hx, ← hy,
    CycleForm.formOfAlgebra_eq_of_frames _ (rows.planeQuotientBasis.map e.toLinearEquiv),
    CycleForm.formOfAlgebra_mapEquiv]
  rfl

section Total

variable {S R : Type u} [CommRing S] [CommRing R] [Nontrivial R] [Algebra S R] {height n : ℕ}
variable (rows : RowPolynomials R height) (D : FerrersIndex.{u} n)
variable [Algebra (CoordinateRing S (ferrersWords D)) R]
variable [IsScalarTower S (CoordinateRing S (ferrersWords D)) R]

/-- The horizontal label polynomial on an actual row fibre is the product of its row polynomials. -/
theorem orderedChartFiber_horizontalPolynomial_eq_rowProduct
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom S (CoordinateRing S (ferrersWords D)) R)).val =
      rows.namedIdeal) :
    (∏ i : OrderedLabel.{u} n, (Polynomial.X - Polynomial.C (orderedChartFiberCoordinate S D R (i, false)))) =
      (rows.rowProduct (Finset.range height)).map (algebraMap R (orderedChartFiberRing S D R)) := by
  let A := orderedChartFiberRing S D R
  let x (i : OrderedLabel.{u} n) := orderedChartFiberCoordinate S D R (i, false)
  let y (i : OrderedLabel.{u} n) := orderedChartFiberCoordinate S D R (i, true)
  let p := IsScalarTower.toAlgHom S (CoordinateRing S (ferrersWords D)) R
  have h := congrArg (fun F : Polynomial (MvPolynomial Bool A) ↦ F.map (pencilSpecialization (0 : A)))
    (orderedChartFiber_cycleForm S D R)
  change (orderedPointForm (fun i ↦ (x i, y i))).map (pencilSpecialization (0 : A)) =
    (((pointOfHom p).cycleForm).map (MvPolynomial.map (algebraMap R A))).map (pencilSpecialization (0 : A)) at h
  rw [Polynomial.map_map, horizontalProjection_map_natural, ← Polynomial.map_map,
    point_cycleForm_eq_rows rows D p hI] at h
  have he : rows.chartCycleForm.map (pencilSpecialization (0 : R)) =
      rows.rowProduct (Finset.range height) := rows.chartCycleForm_map_horizontal
  rw [he] at h
  rw [orderedPointForm, CycleForm.cyclePolynomial_map_pencilSpecialization] at h
  simpa only [CycleForm.blockPolynomial, orderedCycle, Multiset.map_map, Function.comp_def,
    CycleForm.pencilValue, zero_mul, add_zero, Finset.prod_eq_multiset_prod, x] using h

end Total

section Universal

variable (k : Type u) [Field k] [CharZero k] {height n : ℕ} (deg : Fin height → ℕ)
variable (D : FerrersIndex.{u} n)

local notation "R" => RowFactorCoefficientRing k deg
local notation "C'" => CoordinateRing k (ferrersWords D)
local notation "rows" => universalRows k deg

variable [Algebra (CoordinateRing k (ferrersWords D)) (RowFactorCoefficientRing k deg)]
variable [IsScalarTower k (CoordinateRing k (ferrersWords D)) (RowFactorCoefficientRing k deg)]
variable [Module.Flat (RowFactorCoefficientRing k deg)
  (orderedChartFiberRing k D (RowFactorCoefficientRing k deg))]

local notation "A" => orderedChartFiberRing k D R
local notation "x" => (fun i : OrderedLabel n ↦ orderedChartFiberCoordinate k D R (i, false))

private theorem universalRows_labelledPolynomial_dvd_prefix (hn : 0 < n)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom k C' R)).val = (rows).namedIdeal)
    (s : Finset (OrderedLabel.{u} n)) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))) ∣
      ((rows).rowProduct (Finset.range s.card)).map (algebraMap R A) := by
  let e : Fin s.card ≃ ↥s := Fintype.equivOfCardEq (by simp)
  let label : Fin s.card ↪ OrderedLabel.{u} n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hs : (∏ i : Fin s.card, (Polynomial.X - Polynomial.C (x (label i)))) =
      ∏ j ∈ s, (Polynomial.X - Polynomial.C (x j)) := by
    calc
      _ = ∏ j : ↥s, (Polynomial.X - Polynomial.C (x j.val)) :=
        e.prod_comp (fun j ↦ Polynomial.X - Polynomial.C (x j.val))
      _ = _ := Finset.prod_coe_sort (s := s) (f := fun j ↦ Polynomial.X - Polynomial.C (x j))
  have h := universalRows_particleDivisibility_of_flat k deg D hn hI label (⊥ : YoungDiagram)
  simp only [TauCeti.diagramSchurPoly_bot, map_one, one_mul] at h
  rw [hs, prod_betaNumber_bot (fun i ↦ ((rows).polynomial i).map (algebraMap R A)) s.card] at h
  simpa only [rowProduct, Polynomial.map_prod] using h

/-- On a flat base change to universal row coefficients, the tail of the row
product divides the polynomial on any chosen labels. The cutoff is the
number of unselected labels. -/
theorem universalRows_tail_dvd_selectedPolynomial_of_flat (hn : 0 < n)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom k C' R)).val = (rows).namedIdeal)
    (s : Finset (OrderedLabel.{u} n)) :
    ((rows).rowProduct (Finset.Ico (n - s.card) height)).map (algebraMap R A) ∣
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (x i)) := by
  classical
  let p (t : Finset (OrderedLabel.{u} n)) : Polynomial A :=
    ∏ i ∈ t, (Polynomial.X - Polynomial.C (x i))
  have hc : sᶜ.card = n - s.card := by simp [Finset.card_compl]
  obtain ⟨q, hq⟩ := universalRows_labelledPolynomial_dvd_prefix k deg D hn hI sᶜ
  have hTotal := orderedChartFiber_horizontalPolynomial_eq_rowProduct rows D hI
  have h := congrArg (Polynomial.map (algebraMap R A)) (rowProduct_prefix_mul_tail rows sᶜ.card)
  rw [Polynomial.map_mul, ← hTotal, ← Finset.prod_compl_mul_prod s] at h
  let tail := ((rows).rowProduct (Finset.Ico (n - s.card) height)).map (algebraMap R A)
  rw [hq] at h
  have h' : (p sᶜ * q) * tail = p sᶜ * p s := by
    simpa only [p, tail, hc] using h
  change tail ∣ p s
  refine ⟨q, ?_⟩
  have hp : (p sᶜ).Monic := Polynomial.monic_prod_X_sub_C x sᶜ
  apply hp.isRegular.left
  change p sᶜ * p s = p sᶜ * (tail * q)
  calc
    _ = (p sᶜ * q) * tail := h'.symm
    _ = _ := by rw [mul_assoc, mul_comm q tail]

end Universal

section Coefficients

variable {ι R : Type*} [CommRing R] (z : ι → R) (s : Finset ι) {δ r : ℕ}

/-- Divisibility by a power of the characteristic variable kills the
elementary symmetric coefficients whose complementary degree is too low. -/
theorem multiset_esymm_eq_zero_of_pow_dvd_selectedPolynomial
    (hd : (Polynomial.X : Polynomial R) ^ δ ∣ ∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)))
    (hr : r ≤ s.card) (hbound : s.card - δ < r) :
    (s.val.map z).esymm r = 0 := by
  let w := s.val.map z
  let j := s.card - r
  have hj : j < δ := by dsimp [j]; omega
  have hcard : w.card = s.card := by simp [w]
  have hc : w.card - j = r := by rw [hcard]; dsimp [j]; omega
  have hp : (w.map (fun t ↦ Polynomial.X - Polynomial.C t)).prod =
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) := by
    simp only [w, Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod]
  obtain ⟨q, hq⟩ := hd
  have hz : ((w.map (fun t ↦ Polynomial.X - Polynomial.C t)).prod).coeff j = 0 := by
    rw [hp, hq, Polynomial.coeff_X_pow_mul']
    simp only [ite_eq_right (not_le_of_gt hj)]
  have hTaylor := Multiset.prod_X_sub_C_coeff w (k := j) (by rw [hcard]; exact Nat.sub_le _ _)
  rw [hz, hc] at hTaylor
  exact neg_one_pow_mul_eq_zero_iff.mp hTaylor.symm

end Coefficients

end QtSelection.Geometry.RowPolynomials
