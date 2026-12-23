import QtSelection.Algebra.Rees.Grading
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The affine cover of the Rees projective spectrum

Any chosen family of ideal generators gives degree-one standard opens covering
`Proj` of the Rees algebra.
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Algebra.Rees

universe u v

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The element of degree one induced by a chosen generator of the ideal. -/
def generator {ι : Type v} (f : ι → R) (hf : ∀ i, f i ∈ I) (i : ι) : reesAlgebra I :=
  monomial I 1 (f i) (by simpa only [pow_one] using hf i)

variable {ι : Type v} (f : ι → R) (hf : ∀ i, f i ∈ I)

local notation "J" => Ideal.span (Set.range (generator I f hf))

private theorem degreeOne_mem_generatorIdeal (hspan : Ideal.span (Set.range f) = I)
    (r : R) (hr : r ∈ I ^ 1) : monomial I 1 r hr ∈ J := by
  have hr' : r ∈ Ideal.span (Set.range f) := by rw [hspan]; simpa only [pow_one] using hr
  have h : ∀ (t : R) (ht : t ∈ Ideal.span (Set.range f)),
      monomial I 1 t (by simpa only [hspan, pow_one] using ht) ∈ J := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i, rfl⟩ := ht
      exact Ideal.subset_span ⟨i, rfl⟩
    | zero =>
      convert (J).zero_mem using 1
      apply Subtype.ext
      simp [monomial]
    | add x y hx hy hx' hy' =>
      convert add_mem hx' hy' using 1
      apply Subtype.ext
      simp [monomial, map_add]
    | smul a x hx hx' =>
      convert (J).mul_mem_left (algebraMap R (reesAlgebra I) a) hx' using 1
      apply Subtype.ext
      simp [monomial, Polynomial.C_mul_monomial]
  exact h r hr'

private theorem monomial_mem_generatorIdeal (hspan : Ideal.span (Set.range f) = I)
    (n : ℕ) (r : R) (hr : r ∈ I ^ (n + 1)) : monomial I (n + 1) r hr ∈ J := by
  have hr' : r ∈ I * I ^ n := by rwa [← pow_succ']
  have h : ∀ (t : R) (ht : t ∈ I * I ^ n),
      monomial I (n + 1) t (by rwa [pow_succ']) ∈ J := by
    intro t ht
    induction ht using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      have hl := degreeOne_mem_generatorIdeal I f hf hspan x (by simpa only [pow_one] using hx)
      convert Ideal.mul_mem_right (monomial I n y hy) (J) hl using 1
      apply Subtype.ext
      change Polynomial.monomial (n + 1) (x * y) =
        Polynomial.monomial 1 x * Polynomial.monomial n y
      rw [Polynomial.monomial_mul_monomial, Nat.add_comm 1 n]
    | add x hx y hy hx' hy' =>
      convert add_mem hx' hy' using 1
      apply Subtype.ext
      simp [monomial, map_add]
  exact h r hr'

/-- The kernel of the constant coefficient is the ideal spanned by the lifted generators. -/
theorem coeffZero_eq_zero_iff_mem_generatorIdeal (hspan : Ideal.span (Set.range f) = I)
    (p : reesAlgebra I) : p.val.coeff 0 = 0 ↔ p ∈ J := by
  constructor
  · intro hp
    rw [reesAlgebra.as_sum_support p]
    apply Ideal.sum_mem
    intro n hn
    cases n with
    | zero => exact ((Polynomial.mem_support_iff.mp hn) hp).elim
    | succ n => exact monomial_mem_generatorIdeal I f hf hspan n (p.val.coeff (n + 1)) (p.property _)
  · intro hp
    let e : reesAlgebra I →+* R := Polynomial.constantCoeff.comp (reesAlgebra I).val.toRingHom
    have hle : J ≤ RingHom.ker e := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change (Polynomial.monomial 1 (f i)).coeff 0 = 0
      simp [Polynomial.coeff_monomial]
    exact hle hp

/-- A lifted ideal generator is homogeneous of degree one. -/
theorem generator_mem_grading (i : ι) : generator I f hf i ∈ grading I 1 :=
  monomial_mem_grading I _ _ _

/-- The irrelevant ideal in the Rees algebra is the kernel of constant coefficient. -/
theorem mem_irrelevant_iff_coeff_zero (p : reesAlgebra I) :
    p ∈ HomogeneousIdeal.irrelevant (grading I) ↔ p.val.coeff 0 = 0 := by
  rw [HomogeneousIdeal.mem_irrelevant_iff, proj_eq_monomial]
  constructor
  · intro h
    have he := congrArg (fun q : reesAlgebra I ↦ q.val.coeff 0) h
    simpa [monomial, Polynomial.coeff_monomial] using he
  · intro h
    apply Subtype.ext
    simp [monomial, h]

/-- Any generating family for the ideal lifts to generators of the irrelevant ideal. -/
theorem irrelevant_toIdeal_eq_span_generators (hspan : Ideal.span (Set.range f) = I) :
    (HomogeneousIdeal.irrelevant (grading I)).toIdeal = J := by
  apply Ideal.ext
  intro p
  exact (mem_irrelevant_iff_coeff_zero I p).trans (coeffZero_eq_zero_iff_mem_generatorIdeal I f hf hspan p)

/-- The standard opens of the lifted generators cover the entire Rees projective spectrum. -/
theorem iSup_basicOpen_generator_eq_top (hspan : Ideal.span (Set.range f) = I) :
    ⨆ i, Proj.basicOpen (grading I) (generator I f hf i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ (irrelevant_toIdeal_eq_span_generators I f hf hspan).le

/-- The canonical affine cover indexed by the given generators of the Rees ideal. -/
def affineOpenCoverOfGenerators (hspan : Ideal.span (Set.range f) = I) :
    (Proj (grading I)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (grading I) (generator I f hf) (m := fun _ ↦ 1)
    (generator_mem_grading I f hf) (fun _ ↦ Nat.one_pos)
    (irrelevant_toIdeal_eq_span_generators I f hf hspan).le

@[simp]
theorem opensRange_affineOpenCoverOfGenerators (hspan : Ideal.span (Set.range f) = I)
    (i : (affineOpenCoverOfGenerators I f hf hspan).I₀) :
    ((affineOpenCoverOfGenerators I f hf hspan).f i).opensRange =
      Proj.basicOpen (grading I) (generator I f hf i) :=
  Proj.opensRange_awayι _ _ _ _

end QtSelection.Algebra.Rees
