import QtSelection.Geometry.AffineFamily
import QtSelection.Geometry.CycleForm.BlockPencil
import QtSelection.Geometry.QuadraticChart

/-!
# Plane blocks over an arbitrary coefficient ring

A pencil with unit differences between labels in opposite blocks separates
their projected polynomials. Applied to a framed quotient, Cayley–Hamilton
and the Chinese remainder theorem split the embedded family into these
two components. The defining ideals commute with extension of the base ring.
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

open QuadraticChart MvPolynomial

variable {R : Type*} [CommRing R]

private abbrev PlaneQuotient (I : Ideal (Plane (R := R))) :=
  Plane (R := R) ⧸ I

/-- The polynomial giving the chosen linear projection of the plane. -/
def affinePlanePencil (s : R) : Plane (R := R) :=
  X .x + s • X .y

/-- The projected block polynomial pulled back to the plane. -/
def affinePlaneBlockGenerator (D : Multiset (R × R)) (s : R) : Plane (R := R) :=
  Polynomial.aeval (affinePlanePencil s) (blockPolynomial D s)

theorem affinePlaneBlockGenerator_add (D E : Multiset (R × R)) (s : R) :
    affinePlaneBlockGenerator (D + E) s =
      affinePlaneBlockGenerator D s * affinePlaneBlockGenerator E s := by
  simp only [affinePlaneBlockGenerator, blockPolynomial_add, map_mul]

/-- The embedded component obtained by imposing the projected block polynomial. -/
def affinePlaneBlockIdeal (I : Ideal (Plane (R := R))) (D : Multiset (R × R)) (s : R) :
    Ideal (Plane (R := R)) :=
  I ⊔ Ideal.span {affinePlaneBlockGenerator D s}

/-- The equation selecting a block extends to the image cycle with the same slope. -/
theorem affinePlaneBlockGenerator_map {T : Type*} [CommRing T] (f : R →+* T)
    (D : Multiset (R × R)) (s : R) :
    MvPolynomial.map f (affinePlaneBlockGenerator D s) =
      affinePlaneBlockGenerator (D.map fun p ↦ (f p.1, f p.2)) (f s) := by
  have compat : (algebraMap T (Plane (R := T))).comp f =
      (MvPolynomial.map f).comp (algebraMap R (Plane (R := R))) := by
    apply RingHom.ext
    intro r
    exact (MvPolynomial.map_C f r).symm
  simpa only [affinePlaneBlockGenerator, affinePlanePencil, MvPolynomial.map_X] using
    map_aeval_blockPolynomial f (MvPolynomial.map f) compat (X .x) (X .y) D s

/-- The embedded component ideal commutes with arbitrary extension of the coefficient ring. -/
theorem affinePlaneBlockIdeal_baseChange {T : Type*} [CommRing T] (f : R →+* T)
    (I : Ideal (Plane (R := R))) (D : Multiset (R × R)) (s : R) :
    (affinePlaneBlockIdeal I D s).map (MvPolynomial.map f) =
      affinePlaneBlockIdeal (I.map (MvPolynomial.map f))
        (D.map fun p ↦ (f p.1, f p.2)) (f s) := by
  simp only [affinePlaneBlockIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    affinePlaneBlockGenerator_map]

@[simp]
theorem mk_affinePlanePencil (I : Ideal (Plane (R := R))) (s : R) :
    (Ideal.Quotient.mk I) (affinePlanePencil s) =
      Ideal.Quotient.mk I (X .x) + s • Ideal.Quotient.mk I (X .y) := by
  let π : Plane (R := R) →ₐ[R] PlaneQuotient I := Ideal.Quotient.mkₐ R I
  change π (affinePlanePencil s) = π (X .x) + s • π (X .y)
  rw [affinePlanePencil, map_add, map_smul]

/-- The projected characteristic polynomial annihilates the framed quotient. -/
theorem affinePlaneBlockGenerator_mem_of_form_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Ideal (Plane (R := R)))
    (B : Module.Basis ι R (PlaneQuotient I)) {D : Multiset (R × R)} (s : R)
    (h : formOfAlgebra B (Ideal.Quotient.mk I (X .x)) (Ideal.Quotient.mk I (X .y)) =
        cyclePolynomial D) :
    affinePlaneBlockGenerator D s ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (Ideal.Quotient.mkₐ R I) (Polynomial.aeval (affinePlanePencil s) (blockPolynomial D s)) = 0
  rw [← Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ R I)]
  change Polynomial.aeval (Ideal.Quotient.mk I (affinePlanePencil s)) (blockPolynomial D s) = 0
  rw [mk_affinePlanePencil]
  exact aeval_blockPolynomial_eq_zero_of_formOfAlgebra_eq B _ _ s h

/-- The quotient by the component ideal kills the polynomial of its own block. -/
theorem aeval_blockPolynomial_eq_zero_in_affinePlaneBlockIdeal
    (I : Ideal (Plane (R := R))) (D : Multiset (R × R)) (s : R) :
    let J := affinePlaneBlockIdeal I D s
    Polynomial.aeval (Ideal.Quotient.mk J (X .x) + s • Ideal.Quotient.mk J (X .y))
      (blockPolynomial D s) = 0 := by
  dsimp only
  rw [← mk_affinePlanePencil]
  change Polynomial.aeval ((Ideal.Quotient.mkₐ R _) (affinePlanePencil s)) (blockPolynomial D s) = 0
  rw [Polynomial.aeval_algHom_apply]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (show Ideal.span {affinePlaneBlockGenerator D s} ≤ affinePlaneBlockIdeal I D s from le_sup_right)
    (Ideal.subset_span (Set.mem_singleton _))

/-- Two coprime equations whose product belongs to an ideal give complementary components. -/
theorem principalBlocks {A : Type*} [CommRing A] (I : Ideal A) {a b : A}
    (h : IsCoprime a b) (hab : a * b ∈ I) :
    IsCoprime (I ⊔ Ideal.span {a}) (I ⊔ Ideal.span {b}) ∧
      (I ⊔ Ideal.span {a}) ⊓ (I ⊔ Ideal.span {b}) = I := by
  have ha : a ∈ I ⊔ Ideal.span {a} :=
    (le_sup_right : Ideal.span {a} ≤ I ⊔ Ideal.span {a}) (Ideal.subset_span rfl)
  have hb : b ∈ I ⊔ Ideal.span {b} :=
    (le_sup_right : Ideal.span {b} ≤ I ⊔ Ideal.span {b}) (Ideal.subset_span rfl)
  have hc : IsCoprime (I ⊔ Ideal.span {a}) (I ⊔ Ideal.span {b}) := by
    obtain ⟨s, t, ht⟩ := h
    exact Ideal.isCoprime_iff_exists.mpr ⟨s * a, (I ⊔ Ideal.span {a}).mul_mem_left s ha,
      t * b, (I ⊔ Ideal.span {b}).mul_mem_left t hb, ht⟩
  refine ⟨hc, le_antisymm ?_ (le_inf le_sup_left le_sup_left)⟩
  rw [← Ideal.mul_eq_inf_of_isCoprime hc, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
  exact hab

/-- Unit separation produces a comaximal decomposition of the original ideal. -/
theorem affinePlaneBlockIdeal_isCoprime_inf
    {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Ideal (Plane (R := R)))
    (B : Module.Basis ι R (PlaneQuotient I))
    {D E : Multiset (R × R)} {s : R}
    (hSep : ∀ p ∈ D, ∀ q ∈ E, IsUnit (pencilValue s p - pencilValue s q))
    (hForm : formOfAlgebra B (Ideal.Quotient.mk I (X .x)) (Ideal.Quotient.mk I (X .y)) =
        cyclePolynomial (D + E)) :
    IsCoprime (affinePlaneBlockIdeal I D s) (affinePlaneBlockIdeal I E s) ∧
      affinePlaneBlockIdeal I D s ⊓ affinePlaneBlockIdeal I E s = I := by
  apply principalBlocks
  · exact (isCoprime_blockPolynomial_of_isUnit hSep).map (Polynomial.aeval (affinePlanePencil s)).toRingHom
  · rw [← affinePlaneBlockGenerator_add]
    exact affinePlaneBlockGenerator_mem_of_form_eq I B s hForm

end QtSelection.Geometry.CycleForm
