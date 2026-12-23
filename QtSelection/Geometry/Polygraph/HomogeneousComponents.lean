import QtSelection.Geometry.Polygraph.CoordinateRing

/-!
# Homogeneous components of the polygraph

All assignments preserve the degree attached to each coordinate direction.
This gives the horizontal grading and the horizontal–vertical bigrading
on the same polygraph coordinate ring.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

private theorem weightedHomogeneousComponent_monomial {R σ W : Type*} [CommRing R]
    [AddCommMonoid W] [DecidableEq W] (w : σ → W) (d : W) (e : σ →₀ ℕ) (a : R) :
    weightedHomogeneousComponent w d (monomial e a) =
      if d = Finsupp.weight w e then monomial e a else 0 :=
  weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w e a rfl)

/-- Renaming variables with the same weights commutes with component projection,
including when several variables are renamed to the same one. -/
theorem weightedHomogeneousComponent_rename {R σ τ W : Type*} [CommRing R]
    [AddCommMonoid W] [DecidableEq W] (f : σ → τ) (v : τ → W) (d : W) (p : MvPolynomial σ R) :
    weightedHomogeneousComponent v d (rename f p) =
      rename f (weightedHomogeneousComponent (v ∘ f) d p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    have h : Finsupp.weight v (Finsupp.mapDomain f e) = Finsupp.weight (v ∘ f) e := by
      unfold Finsupp.weight
      simp
    rw [rename_monomial, weightedHomogeneousComponent_monomial, weightedHomogeneousComponent_monomial, h]
    split_ifs
    · exact (rename_monomial f e a).symm
    · exact (map_zero (rename f)).symm
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Multiplying by a variable shifts component indices by its weight. -/
theorem weightedHomogeneousComponent_mul_X {R σ : Type*} [CommRing R]
    (w : σ → ℕ) (d : ℕ) (i : σ) (p : MvPolynomial σ R) :
    weightedHomogeneousComponent w (d + w i) (X i * p) =
      X i * weightedHomogeneousComponent w d p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    have h : Finsupp.weight w (Finsupp.single i 1 + e) = Finsupp.weight w e + w i := by
      rw [map_add, Finsupp.weight_single, one_smul, add_comm]
    rw [show X i * monomial e a = monomial (Finsupp.single i 1 + e) a by
      rw [X, monomial_mul_monomial, one_mul]]
    simp only [weightedHomogeneousComponent_monomial, h, Nat.add_right_cancel_iff]
    split_ifs
    · rw [X, monomial_mul_monomial, one_mul]
    · rw [mul_zero]
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]

/-- A multiple of a variable has no components below that variable's weight. -/
theorem weightedHomogeneousComponent_mul_X_eq_zero {R σ : Type*} [CommRing R]
    (w : σ → ℕ) (d : ℕ) (i : σ) (h : d < w i) (p : MvPolynomial σ R) :
    weightedHomogeneousComponent w d (X i * p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    have hweight : Finsupp.weight w (Finsupp.single i 1 + e) = w i + Finsupp.weight w e := by
      rw [map_add, Finsupp.weight_single, one_smul]
    rw [show X i * monomial e a = monomial (Finsupp.single i 1 + e) a by
      rw [X, monomial_mul_monomial, one_mul]]
    rw [weightedHomogeneousComponent_monomial, hweight, ite_eq_right (by omega)]
  | add p q hp hq => simp only [mul_add, map_add, hp, hq, add_zero]

variable {W : Type*} [AddCommMonoid W] [DecidableEq W]
variable (R : Type*) [CommRing R] (ι κ : Type*) (w : Bool → W)

/-- Weights of the original coordinate variables. -/
def orderedAxisWeight : ι × Bool → W := fun i ↦ w i.2

/-- Original and additional coordinate variables carry the same axis weights. -/
def ambientAxisWeight : ((ι × Bool) ⊕ (κ × Bool)) → W :=
  Sum.elim (orderedAxisWeight ι w) (orderedAxisWeight κ w)

theorem sectionEval_weightedHomogeneousComponent (f : κ → ι) (d : W) (p : AmbientRing R ι κ) :
    sectionEval R ι κ f (weightedHomogeneousComponent (ambientAxisWeight ι κ w) d p) =
      weightedHomogeneousComponent (orderedAxisWeight ι w) d (sectionEval R ι κ f p) := by
  let g : ((ι × Bool) ⊕ (κ × Bool)) → ι × Bool := fun v ↦ match v with
    | .inl i => i
    | .inr j => (f j.1, j.2)
  have h : orderedAxisWeight ι w ∘ g = ambientAxisWeight ι κ w := by
    funext v
    cases v <;> rfl
  change rename g (weightedHomogeneousComponent (ambientAxisWeight ι κ w) d p) =
    weightedHomogeneousComponent (orderedAxisWeight ι w) d (rename g p)
  rw [← h, ← weightedHomogeneousComponent_rename]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The intersection of the assignment kernels is homogeneous for every
weight assignment to the two coordinate axes. -/
theorem relations_isHomogeneous :
    (relations R ι κ).IsHomogeneous (weightedHomogeneousSubmodule R (ambientAxisWeight ι κ w)) := by
  intro d p hp
  change (((weightedDecomposition R (ambientAxisWeight ι κ w)).decompose' p d :
    weightedHomogeneousSubmodule R (ambientAxisWeight ι κ w) d) : AmbientRing R ι κ) ∈ relations R ι κ
  rw [weightedDecomposition.decompose'_apply]
  apply Ideal.mem_iInf.mpr
  intro f
  change sectionEval R ι κ f (weightedHomogeneousComponent (ambientAxisWeight ι κ w) d p) = 0
  rw [sectionEval_weightedHomogeneousComponent, show sectionEval R ι κ f p = 0 from Ideal.mem_iInf.mp hp f,
    map_zero]

local notation "P" => AmbientRing R ι κ
local notation "A" => CoordinateRing R ι κ

/-- Projection to a homogeneous component in the polygraph quotient. -/
def coordinateRingHomogeneousComponent (d : W) : A →ₗ[R] A := by
  let q := (Ideal.Quotient.mkₐ R (relations R ι κ)).toLinearMap
  let g := q.comp (weightedHomogeneousComponent (ambientAxisWeight ι κ w) d)
  refine LinearMap.liftOfSurjective (f := q) (M₃ := A) Ideal.Quotient.mk_surjective ⟨g, ?_⟩
  intro p hp
  apply LinearMap.mem_ker.mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact weightedHomogeneousComponent_mem_of_mem R (ambientAxisWeight ι κ w)
    (relations_isHomogeneous R ι κ w) (Ideal.Quotient.eq_zero_iff_mem.mp hp) d

@[simp]
theorem coordinateRingHomogeneousComponent_mk (d : W) (p : P) :
    coordinateRingHomogeneousComponent R ι κ w d (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (relations R ι κ) (weightedHomogeneousComponent (ambientAxisWeight ι κ w) d p) :=
  LinearMap.equivOfSurjective_apply (f := (Ideal.Quotient.mkₐ R (relations R ι κ)).toLinearMap)
    Ideal.Quotient.mk_surjective _

theorem restrict_coordinateRingHomogeneousComponent (f : κ → ι) (d : W) (a : A) :
    restrict R ι κ f (coordinateRingHomogeneousComponent R ι κ w d a) =
      weightedHomogeneousComponent (orderedAxisWeight ι w) d (restrict R ι κ f a) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [coordinateRingHomogeneousComponent_mk, restrict_mk, restrict_mk, sectionEval_weightedHomogeneousComponent]

/-- Every function in the polygraph ring is a finite sum of its weighted components. -/
theorem exists_sum_coordinateRingHomogeneousComponent (a : A) :
    ∃ s : Finset W, ∑ d ∈ s, coordinateRingHomogeneousComponent R ι κ w d a = a := by
  classical
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  let h := weightedHomogeneousComponent_finsupp (w := ambientAxisWeight ι κ w) p
  refine ⟨h.toFinset, ?_⟩
  simp only [coordinateRingHomogeneousComponent_mk, ← map_sum]
  rw [← finsum_eq_sum _ h, sum_weightedHomogeneousComponent]

end QtSelection.Geometry.Polygraph
