import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.HilbertChow

/-!
# Punctual Hilbert charts and nilpotent coordinate matrices
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial

universe u

private theorem form_map_coordinate {ι R : Type u} [CommRing R] [Fintype ι] [DecidableEq ι]
    (x y : Matrix ι ι R) (b : Bool) :
    (CycleForm.form x y).map (eval (fun c : Bool ↦ if c = b then (1 : R) else 0)) =
      (if b then y else x).charpoly := by
  cases b <;> rw [CycleForm.form, ← Matrix.charpoly_map] <;>
    congr 1 <;> ext i j <;> simp [CycleForm.pencil]

private theorem orderedPointForm_origin {R : Type u} [CommRing R] (n : ℕ) :
    orderedPointForm (fun _ : OrderedLabel.{u} n ↦ ((0, 0) : R × R)) = Polynomial.X ^ n := by
  rw [orderedPointForm_eq_diagonal, CycleForm.form_diagonal]
  simp

/-- A commuting pair over a domain has cycle supported entirely at the origin
exactly when its two operators are nilpotent. -/
theorem matrixPoint_cycleForm_eq_origin_iff {R : Type u} [CommRing R] [IsDomain R]
    {n : ℕ} {w : OrderedLabel.{u} n → ℕ × ℕ} (P : MatrixPoint R w) :
    P.cycleForm = orderedPointForm (fun _ : OrderedLabel.{u} n ↦ ((0, 0) : R × R)) ↔
      IsNilpotent P.x ∧ IsNilpotent P.y := by
  rw [orderedPointForm_origin, MatrixPoint.cycleForm]
  constructor
  · intro h
    have hCoord (b : Bool) : (if b then P.y else P.x).charpoly = Polynomial.X ^ n := by
      rw [← form_map_coordinate, h, Polynomial.map_pow, Polynomial.map_X]
    have hNil (A : Matrix (OrderedLabel.{u} n) (OrderedLabel.{u} n) R)
        (hA : A.charpoly = Polynomial.X ^ n) : IsNilpotent A := by
      refine ⟨n, ?_⟩
      simpa only [hA, map_pow, Polynomial.aeval_X] using A.aeval_self_charpoly
    exact ⟨hNil P.x (hCoord false), hNil P.y (hCoord true)⟩
  · rintro ⟨hx, hy⟩
    simpa [CycleForm.linearForm] using
      CycleForm.form_punctual ((0, 0) : R × R) P.x P.y P.commute hx hy

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}

/-- The symmetric-product point corresponding to `n` copies of the origin. -/
def punctualOrigin (n : ℕ) : Spec (CommRingCat.of S) ⟶ symmetricPointSpace S n :=
  orderedPointOf S (fun _ : OrderedLabel.{u} n ↦ ((0, 0) : S × S)) ≫
    orderedToSymmetricPointSpace S n

/-- The scheme-theoretic punctual Hilbert fibre at the origin. -/
abbrev punctualHilbert (hn : 0 < n) : Scheme.{u} :=
  pullback (ferrersHilbertChow S hn) (punctualOrigin S n)

section Ideals

omit [Algebra ℚ S]

variable (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Universal" => pointOfHom (AlgHom.id S Chart)

/-- The punctual cycle equations in the Ferrers chart, using every coefficient
of the bivariate characteristic pencil. -/
def punctualCycleIdeal : Ideal Chart :=
  Ideal.span (Set.range fun i : CycleIndex.{u} n ↦ cycleCoefficient i (Universal).cycleForm -
    algebraMap S Chart (cycleCoefficient i (orderedPointForm
      (fun _ : OrderedLabel.{u} n ↦ ((0, 0) : S × S)))))

private theorem origin_coefficient_map {R : Type u} [CommRing R] [Algebra S R]
    (i : CycleIndex.{u} n) :
    algebraMap S R (cycleCoefficient i (orderedPointForm
      (fun _ : OrderedLabel.{u} n ↦ ((0, 0) : S × S)))) =
    cycleCoefficient i (orderedPointForm (fun _ : OrderedLabel.{u} n ↦ ((0, 0) : R × R))) := by
  have h := congrArg (cycleCoefficient i) (orderedPointForm_map (algebraMap S R)
    (fun _ : OrderedLabel.{u} n ↦ ((0, 0) : S × S)))
  simpa only [cycleCoefficient, Polynomial.coeff_map, MvPolynomial.coeff_map, map_zero] using h

/-- The full punctual cycle equations impose exactly the origin characteristic form. -/
theorem punctualCycleIdeal_le_ker_iff {R : Type u} [CommRing R] [Algebra S R]
    (f : Chart →ₐ[S] R) :
    punctualCycleIdeal S D ≤ RingHom.ker f.toRingHom ↔
      (pointOfHom f).cycleForm = orderedPointForm (fun _ : OrderedLabel.{u} n ↦ ((0, 0) : R × R)) := by
  have hPoint : pointOfHom f = (Universal).map f.toRingHom := by
    simpa only [AlgHom.comp_id] using pointOfHom_comp f (AlgHom.id S Chart)
  have hMap (i : CycleIndex.{u} n) :
      f.toRingHom (cycleCoefficient i (Universal).cycleForm) = cycleCoefficient i (pointOfHom f).cycleForm := by
    rw [hPoint]
    change _ = cycleCoefficient i (CycleForm.form ((Universal).x.map f.toRingHom)
      ((Universal).y.map f.toRingHom))
    rw [CycleForm.form_map]
    simp only [cycleCoefficient, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rfl
  have hOrigin (i : CycleIndex.{u} n) :
      f.toRingHom (algebraMap S Chart (cycleCoefficient i (orderedPointForm
        (fun _ : OrderedLabel.{u} n ↦ ((0, 0) : S × S))))) =
      cycleCoefficient i (orderedPointForm (fun _ : OrderedLabel.{u} n ↦ ((0, 0) : R × R))) :=
    (f.commutes _).trans (origin_coefficient_map S i)
  simp only [punctualCycleIdeal, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe,
    RingHom.mem_ker, map_sub, sub_eq_zero, hMap, hOrigin]
  constructor
  · intro h
    rw [MatrixPoint.cycleForm, orderedPointForm_eq_diagonal] at h ⊢
    exact cycleForm_eq_of_coefficients (n := n) (by simp) (by simp) h
  · intro h i
    exact congrArg (cycleCoefficient i) h

end Ideals

end QtSelection.Geometry.MonomialChart.Atlas
