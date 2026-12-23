import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalDistinctWitness
import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc

/-!
# The pencil discriminant open of a Ferrers chart

The discriminant of the universal pencil commutes with specialization.
Its basic open lies in the image of the ordered chart's distinct-label open.
-/

universe u

noncomputable section

open scoped Polynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open Polynomial Representable

private theorem monic_discr_map {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) {p : R[X]} (hp : p.Monic) : f p.discr = (p.map f).discr := by
  rcases subsingleton_or_nontrivial T with hT | hT
  · exact Subsingleton.elim _ _
  by_cases hdeg : p.natDegree = 0
  · obtain rfl := eq_one_of_monic_natDegree_zero hp hdeg
    have hR : (1 : R[X]).discr = 1 := by simpa only [map_one] using discr_C (1 : R)
    have hOne : (1 : T[X]).discr = 1 := by simpa only [map_one] using discr_C (1 : T)
    rw [hR, map_one, Polynomial.map_one, hOne]
  · have h := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
    have hmap : 0 < (p.map f).degree := natDegree_pos_iff_degree_pos.mp (by
      rw [hp.natDegree_map f]
      exact Nat.pos_of_ne_zero hdeg)
    have hr := congrArg f (resultant_deriv h)
    rw [← resultant_map_map, ← derivative_map, map_mul, map_mul, map_pow, map_neg,
      hp.leadingCoeff, map_one, mul_one] at hr
    have hr' := resultant_deriv hmap
    rw [hp.natDegree_map f, (hp.map f).leadingCoeff, mul_one] at hr'
    exact (isUnit_neg_one.pow _).mul_left_cancel (hr.symm.trans hr')

private theorem monic_discr_ne_zero_iff_separable {K : Type*} [Field K] {p : K[X]} (hp : p.Monic) :
    p.discr ≠ 0 ↔ p.Separable := by
  by_cases hdeg : p.natDegree = 0
  · obtain rfl := eq_one_of_monic_natDegree_zero hp hdeg
    have hK : (1 : K[X]).discr = 1 := by simpa only [map_one] using discr_C (1 : K)
    simp [hK]
  · have hd := natDegree_derivative_le p
    let t := p.natDegree - 1 - p.derivative.natDegree
    have ht : p.derivative.natDegree + t = p.natDegree - 1 := Nat.add_sub_of_le hd
    have hBound : resultant p p.derivative p.natDegree (p.natDegree - 1) = resultant p p.derivative := by
      rw [← ht, resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree, hp.leadingCoeff,
        one_pow, one_mul]
    have h := resultant_deriv (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg))
    rw [hBound, hp.leadingCoeff, mul_one] at h
    rw [separable_def, ← isUnit_resultant_iff_isCoprime hp, isUnit_iff_ne_zero, h]
    simp

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "ReducedRing" => reducedOrderedChartRing S D
local notation "universal" => pointOfHom (AlgHom.id S ChartRing)

/-- The discriminant of the characteristic polynomial of the universal pencil. -/
def ferrersPencilDiscriminant (s : ChartRing) : ChartRing :=
  ((universal).x + s • (universal).y).discr

/-- The universal discriminant specializes to the discriminant of the pencil at any point. -/
theorem eval_ferrersPencilDiscriminant {K : Type u} [CommRing K] [Algebra S K]
    (f : ChartRing →ₐ[S] K) (s : ChartRing) :
    f (ferrersPencilDiscriminant S D s) =
      ((pointOfHom f).x + f s • (pointOfHom f).y).discr := by
  have hPoint : (universal).map f.toRingHom = pointOfHom f := by
    simpa only [AlgHom.comp_id] using (pointOfHom_comp f (AlgHom.id S ChartRing)).symm
  have hMatrix : ((universal).x + s • (universal).y).map f.toRingHom =
      (pointOfHom f).x + f s • (pointOfHom f).y := by
    rw [← hPoint]
    ext i j
    change f ((universal).x i j + s * (universal).y i j) =
      f ((universal).x i j) + f s * f ((universal).y i j)
    rw [map_add, map_mul]
  change f.toRingHom ((universal).x + s • (universal).y).charpoly.discr = _
  rw [monic_discr_map f.toRingHom (Matrix.charpoly_monic _), ← Matrix.charpoly_map, hMatrix]
  rfl

/-- At a field-valued chart point with a compatible ordered cycle, the pencil discriminant
is nonzero exactly when the chosen projection separates the list. -/
theorem eval_ferrersPencilDiscriminant_ne_zero_iff {K : Type u} [Field K] [Algebra S K]
    (f : ChartRing →ₐ[S] K) (s : ChartRing) (p : OrderedLabel.{u} n → K × K)
    (hCycle : (pointOfHom f).cycleForm = orderedPointForm p) :
    f (ferrersPencilDiscriminant S D s) ≠ 0 ↔
      Function.Injective (fun i ↦ CycleForm.pencilValue (f s) (p i)) := by
  rw [eval_ferrersPencilDiscriminant S D f s, Matrix.discr,
    monic_discr_ne_zero_iff_separable (Matrix.charpoly_monic _)]
  have h := congrArg (Polynomial.map (CycleForm.pencilSpecialization (f s))) hCycle
  simp only [MatrixPoint.cycleForm, CycleForm.form_map_pencilSpecialization, orderedPointForm,
    CycleForm.cyclePolynomial_map_pencilSpecialization, CycleForm.blockPolynomial, orderedCycle,
    Multiset.map_map, Function.comp_def] at h
  rw [h]
  exact Polynomial.separable_prod_X_sub_C_iff

attribute [local instance] chartGeometricResidueAlgebra

/-- The pencil discriminant's basic open is covered by the image of the distinct-label open. -/
theorem ferrersPencilDiscriminant_basicOpen_subset_vandermonde_image (hn : 0 < n) (s : ChartRing) :
    (PrimeSpectrum.basicOpen (ferrersPencilDiscriminant S D s) : Set (PrimeSpectrum ChartRing)) ⊆
      PrimeSpectrum.comap (algebraMap ChartRing ReducedRing) ''
        (PrimeSpectrum.basicOpen (reducedOrderedChartVandermonde S D hn) : Set (PrimeSpectrum ReducedRing)) := by
  intro x hx
  let f := chartGeometricResidueHom S D x
  apply mem_reducedOrderedChartVandermonde_image_of_geometricPencil_separable S D hn x (f s)
  apply (monic_discr_ne_zero_iff_separable (Matrix.charpoly_monic _)).mp
  change ((pointOfHom f).x + f s • (pointOfHom f).y).discr ≠ 0
  rw [← eval_ferrersPencilDiscriminant S D f s]
  intro h
  let q : PrimeSpectrum (AlgebraicClosure x.asIdeal.ResidueField) := ⟨⊥, Ideal.isPrime_bot⟩
  have hmem : ferrersPencilDiscriminant S D s ∈ (PrimeSpectrum.comap f.toRingHom q).asIdeal := by
    change f (ferrersPencilDiscriminant S D s) ∈ (⊥ : Ideal (AlgebraicClosure x.asIdeal.ResidueField))
    rw [h]
    exact (⊥ : Ideal (AlgebraicClosure x.asIdeal.ResidueField)).zero_mem
  rw [show PrimeSpectrum.comap f.toRingHom q = x from chartGeometricResidueHom_comap_bot S D x] at hmem
  exact (PrimeSpectrum.mem_basicOpen _ x).mp hx hmem

/-- If a pencil discriminant is a non-zero-divisor on the reduced Hilbert chart,
its principal open detects scalar faithfulness of the ordered evaluation determinant. -/
theorem reducedOrderedChartVandermonde_faithful_of_pencilDiscriminant [IsReduced ChartRing]
    (hn : 0 < n) (s : ChartRing) (hs : ferrersPencilDiscriminant S D s ∈ nonZeroDivisors ChartRing) :
    Function.Injective (fun r : ChartRing ↦ r • reducedOrderedChartVandermonde S D hn) := by
  let d := ferrersPencilDiscriminant S D s
  have hinj : Function.Injective (algebraMap ChartRing (Localization.Away d)) :=
    IsLocalization.injective (Localization.Away d) (Submonoid.powers_le.mpr hs)
  have hker : RingHom.ker (algebraMap ChartRing (Localization.Away d)) ≤ nilradical ChartRing := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  have hdense : DenseRange (PrimeSpectrum.comap (algebraMap ChartRing (Localization.Away d))) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr hker
  rw [DenseRange, PrimeSpectrum.localization_away_comap_range (Localization.Away d) d] at hdense
  exact (reducedOrderedChartVandermonde_faithful_iff_dense S D hn).mpr
    (hdense.mono (ferrersPencilDiscriminant_basicOpen_subset_vandermonde_image S D hn s))

end QtSelection.Geometry.MonomialChart.Atlas
