import QtSelection.Geometry.RowPolynomial.AtlasCycle
import QtSelection.Geometry.RowPolynomial.TangentChart

/-!
# Shifted monomial row charts

A diagram placed at a horizontal centre has row polynomials given by powers
of the corresponding linear factor. Successive rows divide each other.
When two centres have invertible difference, the product rows give the
embedded disjoint union.
-/

noncomputable section

open Polynomial

namespace QtSelection.Geometry.RowPolynomials

open QuadraticChart (Plane)

universe u

variable (R : Type u) [CommRing R] {height : ℕ}

/-- The rows of a monomial diagram translated to the horizontal centre `a`. -/
def atCentre (a : R) (mu : YoungDiagram) : RowPolynomials R (mu.colLen 0) where
  polynomial i := (X - C a) ^ mu.rowLen i
  monic i := (monic_X_sub_C a).pow _
  adjacent_dvd i := pow_dvd_pow _ (mu.rowLen_anti i (i + 1) (Nat.le_succ i))
  tail_eq_one i hi := by rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi, pow_zero]

@[simp] theorem atCentre_polynomial (a : R) (mu : YoungDiagram) (i : ℕ) :
    (atCentre R a mu).polynomial i = (X - C a) ^ mu.rowLen i :=
  rfl

/-- Take the product of the two shifted row polynomials in every row. -/
def productAtCentres (a b : R) (lam mu : YoungDiagram) :
    RowPolynomials R (max (lam.colLen 0) (mu.colLen 0)) where
  polynomial i := (atCentre R a lam).polynomial i * (atCentre R b mu).polynomial i
  monic i := ((atCentre R a lam).monic i).mul ((atCentre R b mu).monic i)
  adjacent_dvd i := mul_dvd_mul ((atCentre R a lam).adjacent_dvd i) ((atCentre R b mu).adjacent_dvd i)
  tail_eq_one i hi := by
    rw [(atCentre R a lam).tail_eq_one i ((le_max_left _ _).trans hi),
      (atCentre R b mu).tail_eq_one i ((le_max_right _ _).trans hi), mul_one]

@[simp] theorem productAtCentres_polynomial (a b : R) (lam mu : YoungDiagram) (i : ℕ) :
    (productAtCentres R a b lam mu).polynomial i =
      (X - C a) ^ lam.rowLen i * (X - C b) ^ mu.rowLen i :=
  rfl

@[simp] theorem natDegree_atCentre_polynomial [Nontrivial R] (a : R) (mu : YoungDiagram) (i : ℕ) :
    ((atCentre R a mu).polynomial i).natDegree = mu.rowLen i := by
  rw [atCentre_polynomial, (monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one]

@[simp] theorem length_atCentre [Nontrivial R] (a : R) (mu : YoungDiagram) :
    (atCentre R a mu).length = mu.card := by
  rw [length, Fin.sum_univ_eq_sum_range fun i ↦ ((atCentre R a mu).polynomial i).natDegree]
  simp only [natDegree_atCentre_polynomial]
  exact (YoungDiagram.card_eq_sum_range_rowLen mu le_rfl).symm

@[simp] theorem natDegree_productAtCentres_polynomial [Nontrivial R]
    (a b : R) (lam mu : YoungDiagram) (i : ℕ) :
    ((productAtCentres R a b lam mu).polynomial i).natDegree = lam.rowLen i + mu.rowLen i := by
  change (((atCentre R a lam).polynomial i) * ((atCentre R b mu).polynomial i)).natDegree = _
  rw [((atCentre R a lam).monic i).natDegree_mul ((atCentre R b mu).monic i),
    natDegree_atCentre_polynomial, natDegree_atCentre_polynomial]

@[simp] theorem length_productAtCentres [Nontrivial R] (a b : R) (lam mu : YoungDiagram) :
    (productAtCentres R a b lam mu).length = lam.card + mu.card := by
  rw [length, Fin.sum_univ_eq_sum_range fun i ↦ ((productAtCentres R a b lam mu).polynomial i).natDegree]
  simp only [natDegree_productAtCentres_polynomial, Finset.sum_add_distrib]
  rw [← YoungDiagram.card_eq_sum_range_rowLen lam (le_max_left _ _),
    ← YoungDiagram.card_eq_sum_range_rowLen mu (le_max_right _ _)]

variable {R} {S : Type u} [CommRing S]

@[simp] theorem atCentre_map (f : R →+* S) (a : R) (mu : YoungDiagram) :
    (atCentre R a mu).map f = atCentre S (f a) mu := by
  apply RowPolynomials.ext
  funext i
  change ((X - C a) ^ mu.rowLen i).map f = (X - C (f a)) ^ mu.rowLen i
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

@[simp] theorem productAtCentres_map (f : R →+* S) (a b : R) (lam mu : YoungDiagram) :
    (productAtCentres R a b lam mu).map f = productAtCentres S (f a) (f b) lam mu := by
  apply RowPolynomials.ext
  funext i
  change (((atCentre R a lam).polynomial i) * ((atCentre R b mu).polynomial i)).map f = _
  rw [Polynomial.map_mul]
  change ((atCentre R a lam).map f).polynomial i * ((atCentre R b mu).map f).polynomial i = _
  rw [atCentre_map, atCentre_map]
  rfl

/-- Base change commutes with renaming the row chart to the atlas plane. -/
theorem namedIdeal_map (D : RowPolynomials R height) (f : R →+* S) :
    D.namedIdeal.map (MvPolynomial.map f) = (D.map f).namedIdeal := by
  rw [namedIdeal, namedIdeal, ← D.planeIdeal_map f, Ideal.map_map, Ideal.map_map]
  congr 1
  unfold namedPlaneEquiv
  exact MvPolynomial.map_comp_rename f _

/-- The shifted diagram family commutes with extension of coefficients. -/
theorem namedFamily_atCentre_baseChange [Nontrivial R] [Nontrivial S]
    (f : R →+* S) (a : R) (mu : YoungDiagram) :
    ((atCentre R a mu).namedFamily (length_atCentre R a mu)).baseChange f =
      (atCentre S (f a) mu).namedFamily (length_atCentre S (f a) mu) := by
  apply AffineFamily.ext
  change (atCentre R a mu).namedIdeal.map (MvPolynomial.map f) = (atCentre S (f a) mu).namedIdeal
  rw [namedIdeal_map, atCentre_map]

/-- The product family of two shifted diagrams commutes with extension of coefficients. -/
theorem namedFamily_productAtCentres_baseChange [Nontrivial R] [Nontrivial S]
    (f : R →+* S) (a b : R) (lam mu : YoungDiagram) :
    ((productAtCentres R a b lam mu).namedFamily (length_productAtCentres R a b lam mu)).baseChange f =
      (productAtCentres S (f a) (f b) lam mu).namedFamily (length_productAtCentres S (f a) (f b) lam mu) := by
  apply AffineFamily.ext
  change (productAtCentres R a b lam mu).namedIdeal.map (MvPolynomial.map f) =
    (productAtCentres S (f a) (f b) lam mu).namedIdeal
  rw [namedIdeal_map, productAtCentres_map]

variable (R)

private theorem isCoprime_atCentre_row (a b : R) (lam mu : YoungDiagram)
    (h : IsUnit (a - b)) (i : ℕ) :
    IsCoprime ((atCentre R a lam).polynomial i) ((atCentre R b mu).polynomial i) :=
  (Polynomial.isCoprime_X_sub_C_of_isUnit_sub h).pow

private theorem isCoprime_atCentre_ideal (a b : R) (lam mu : YoungDiagram) (h : IsUnit (a - b)) :
    IsCoprime (atCentre R a lam).ideal (atCentre R b mu).ideal := by
  let L := atCentre R a lam
  let M := atCentre R b mu
  obtain ⟨u, v, huv⟩ := isCoprime_atCentre_row R a b lam mu h 0
  have hC {h : ℕ} (D : RowPolynomials R h) (w : Polynomial R) :
      C (w * D.polynomial 0) ∈ D.ideal := by
    rw [map_mul]
    apply Ideal.mul_mem_left
    exact D.generator_mem_ideal 0
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨_, hC L u, _, hC M v, by
      rw [← map_add, huv, map_one]⟩

private theorem namedIdeal_eq_map_iterated (D : RowPolynomials R height) :
    D.namedIdeal = D.ideal.map ((namedPlaneEquiv R).toRingHom.comp (planeEquiv R).symm.toRingHom) := by
  rw [namedIdeal, ← Ideal.map_map]
  congr 1
  exact (Ideal.map_symm (planeEquiv R).toRingEquiv).symm

/-- Shifted diagram families at centres with invertible difference are disjoint. -/
theorem coprime_namedFamily_atCentre [Nontrivial R] (a b : R) (lam mu : YoungDiagram)
    (h : IsUnit (a - b)) :
    IsCoprime ((atCentre R a lam).namedFamily (length_atCentre R a lam)).ideal
      ((atCentre R b mu).namedFamily (length_atCentre R b mu)).ideal := by
  change IsCoprime (atCentre R a lam).namedIdeal (atCentre R b mu).namedIdeal
  rw [namedIdeal_eq_map_iterated, namedIdeal_eq_map_iterated]
  exact isCoprime_map _ (isCoprime_atCentre_ideal R a b lam mu h)

private theorem productAtCentres_ideal_eq_inf (a b : R) (lam mu : YoungDiagram)
    (h : IsUnit (a - b)) :
    (productAtCentres R a b lam mu).ideal = (atCentre R a lam).ideal ⊓ (atCentre R b mu).ideal := by
  ext p
  change (∀ i, (atCentre R a lam).polynomial i * (atCentre R b mu).polynomial i ∣ p.coeff i) ↔
    (∀ i, (atCentre R a lam).polynomial i ∣ p.coeff i) ∧
      (∀ i, (atCentre R b mu).polynomial i ∣ p.coeff i)
  constructor
  · intro hp
    exact ⟨fun i ↦ (dvd_mul_right _ _).trans (hp i), fun i ↦ (dvd_mul_left _ _).trans (hp i)⟩
  · rintro ⟨hlam, hmu⟩ i
    exact (isCoprime_atCentre_row R a b lam mu h i).mul_dvd (hlam i) (hmu i)

/-- The family defined by the product rows is the actual embedded disjoint union. -/
theorem namedFamily_productAtCentres_eq_disjointUnion [Nontrivial R]
    (a b : R) (lam mu : YoungDiagram) (h : IsUnit (a - b)) :
    (productAtCentres R a b lam mu).namedFamily (length_productAtCentres R a b lam mu) =
      ((atCentre R a lam).namedFamily (length_atCentre R a lam)).disjointUnion
        ((atCentre R b mu).namedFamily (length_atCentre R b mu))
        (coprime_namedFamily_atCentre R a b lam mu h) := by
  apply AffineFamily.ext
  change (productAtCentres R a b lam mu).namedIdeal =
    (atCentre R a lam).namedIdeal ⊓ (atCentre R b mu).namedIdeal
  rw [namedIdeal_eq_map_iterated, productAtCentres_ideal_eq_inf R a b lam mu h,
    map_inf_of_isCoprime _ (isCoprime_atCentre_ideal R a b lam mu h),
    ← namedIdeal_eq_map_iterated, ← namedIdeal_eq_map_iterated]

/-- At coincident centres the product charts give the diagram with the sums of the rows. -/
theorem namedFamily_productAtCentres_same [Nontrivial R] (a : R) (lam mu nu : YoungDiagram)
    (hnu : ∀ i, nu.rowLen i = lam.rowLen i + mu.rowLen i)
    (hcard : nu.card = lam.card + mu.card) :
    (productAtCentres R a a lam mu).namedFamily (length_productAtCentres R a a lam mu) =
      (atCentre R a nu).namedFamily ((length_atCentre R a nu).trans hcard) := by
  apply AffineFamily.ext
  change (productAtCentres R a a lam mu).namedIdeal = (atCentre R a nu).namedIdeal
  rw [namedIdeal_eq_map_iterated, namedIdeal_eq_map_iterated]
  congr 1
  ext p
  change (∀ i, (X - C a) ^ lam.rowLen i * (X - C a) ^ mu.rowLen i ∣ p.coeff i) ↔
    ∀ i, (X - C a) ^ nu.rowLen i ∣ p.coeff i
  simp only [hnu, pow_add]

open MonomialTangent in
/-- The unshifted chart cuts out exactly the monomial diagram ideal. -/
theorem planeIdeal_atCentre_zero (mu : YoungDiagram) :
    (atCentre R 0 mu).planeIdeal = MonomialTangent.diagramIdeal R mu := by
  ext p
  rw [mem_diagramIdeal_iff]
  change (∀ i, (X - C (0 : R)) ^ mu.rowLen i ∣ (planeEquiv R p).coeff i) ↔ _
  simp only [map_zero, sub_zero]
  simp_rw [Polynomial.X_pow_dvd_iff, planeEquiv_coeff_cellExponent]
  constructor
  · intro h d hd
    simpa only [cellExponent_roundTrip] using h (d 1) (d 0)
      (YoungDiagram.mem_iff_lt_rowLen.mp hd)
  · intro h i j hj
    apply h
    simpa only [cellExponent_one, cellExponent_zero] using
      (YoungDiagram.mem_iff_lt_rowLen.mpr hj : (i, j) ∈ mu)

/-- The family of the unshifted chart has the named monomial diagram ideal. -/
theorem ideal_namedFamily_atCentre_zero [Nontrivial R] (mu : YoungDiagram) :
    ((atCentre R 0 mu).namedFamily (length_atCentre R 0 mu)).ideal =
      (MonomialTangent.diagramIdeal R mu).map (namedPlaneEquiv R).toRingHom := by
  change (atCentre R 0 mu).namedIdeal = _
  rw [namedIdeal, planeIdeal_atCentre_zero]

end QtSelection.Geometry.RowPolynomials
