import QtSelection.Geometry.Polygraph.InitialArrangementQuotient

/-!
# A polynomial extension of the smaller polygraph
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

private def pairHorizontalIdeal (R : Type*) [CommRing R] :
    Ideal (MvPolynomial (Unit × Bool) R) :=
  Ideal.span {X ((), false)}

private def pairToPolynomial (R : Type*) [CommRing R] :
    (MvPolynomial (Unit × Bool) R ⧸ pairHorizontalIdeal R) →ₐ[R] Polynomial R := by
  let f : MvPolynomial (Unit × Bool) R →ₐ[R] Polynomial R :=
    aeval fun v ↦ if v.2 then Polynomial.X else 0
  have hf : pairHorizontalIdeal R ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ rfl
    change f (X ((), false)) = 0
    simp [f]
  exact Ideal.Quotient.liftₐ _ f fun _ hp ↦ hf hp

private def fromPolynomial (R : Type*) [CommRing R] :
    Polynomial R →ₐ[R] (MvPolynomial (Unit × Bool) R ⧸ pairHorizontalIdeal R) :=
  Polynomial.aeval (Ideal.Quotient.mk _ (X ((), true)))

private def pairHorizontalQuotientEquiv (R : Type*) [CommRing R] :
    (MvPolynomial (Unit × Bool) R ⧸ pairHorizontalIdeal R) ≃ₐ[R] Polynomial R := by
  let f := pairToPolynomial R
  let g := fromPolynomial R
  have hf : f (Ideal.Quotient.mk (pairHorizontalIdeal R) (X ((), true))) = Polynomial.X := by
    change (aeval (R := R) (fun v : Unit × Bool ↦ if v.2 then
      (Polynomial.X : Polynomial R) else 0)) (X ((), true)) = _
    simp
  have hg : g Polynomial.X = Ideal.Quotient.mk (pairHorizontalIdeal R) (X ((), true)) :=
    Polynomial.aeval_X _
  apply AlgEquiv.ofAlgHom f g
  · apply Polynomial.algHom_ext
    change f (g Polynomial.X) = Polynomial.X
    rw [hg, hf]
  · ext v
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
    let q := Ideal.Quotient.mkₐ R (pairHorizontalIdeal R)
    have he : (g.comp f).comp q = q := by
      apply MvPolynomial.algHom_ext
      rintro ⟨⟨⟩, b⟩
      cases b
      · change g (f (Ideal.Quotient.mk _ (X ((), false)))) = Ideal.Quotient.mk _ (X ((), false))
        rw [show Ideal.Quotient.mk (pairHorizontalIdeal R) (X ((), false)) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero, map_zero]
      · change g (f (Ideal.Quotient.mk _ (X ((), true)))) = Ideal.Quotient.mk _ (X ((), true))
        rw [hf, hg]
    exact DFunLike.congr_fun he p

private def polyQuotientOfPairEquiv {R A W : Type*} [CommRing R] [CommRing A] [CommRing W]
    [Algebra R A] [Algebra R W] (e : A ≃ₐ[R] MvPolynomial (Unit × Bool) W)
    (x : A) (hx : e x = X ((), false)) :
    (A ⧸ Ideal.span {x}) ≃ₐ[R] Polynomial W := by
  have h : pairHorizontalIdeal W = (Ideal.span {x}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun p ↦ Ideal.span {p}) hx.symm
  exact (Ideal.quotientEquivAlg _ _ e h).trans ((pairHorizontalQuotientEquiv W).restrictScalars R)

private theorem polyQuotientOfPairEquiv_mk {R A W : Type*}
    [CommRing R] [CommRing A] [CommRing W] [Algebra R A] [Algebra R W]
    (e : A ≃ₐ[R] MvPolynomial (Unit × Bool) W) (x : A) (hx : e x = X ((), false)) (a : A) :
    polyQuotientOfPairEquiv e x hx (Ideal.Quotient.mk _ a) =
      (aeval fun v : Unit × Bool ↦ if v.2 then (Polynomial.X : Polynomial W) else 0) (e a) :=
  rfl

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι] [Fintype κ]

local notation "W" => CoordinateRing R ι κ
local notation "A" => CoordinateRing R (Unit ⊕ ι) κ
local notation "F" => insideAssignmentFamily Unit ι κ
local notation "J" => initialArrangementIdeal R ι κ
local notation "q" => Ideal.Quotient.mk (relations R (Unit ⊕ ι) κ)

/-- Haiman's initial arrangement quotient is a polynomial extension of the
polygraph with the distinguished original label removed. -/
def initialArrangementQuotientEquivPolynomial :
    (A ⧸ J) ≃ₐ[R] Polynomial W := by
  let e := outsideOriginalPolynomialEquiv R Unit ι κ
  let x := assignmentFamilyHorizontalCoordinate R (Unit ⊕ ι) κ F (.inl (Sum.inl ()))
  refine (initialArrangementQuotientEquivCut R ι κ).trans (polyQuotientOfPairEquiv e x ?_)
  exact outsideOriginalPolynomialEquiv_X_outside R Unit ι κ () false

private theorem initialArrangementQuotientEquivPolynomial_mk (p : AmbientRing R (Unit ⊕ ι) κ) :
    initialArrangementQuotientEquivPolynomial R ι κ (Ideal.Quotient.mk J (q p)) =
      (aeval fun v : Unit × Bool ↦ if v.2 then (Polynomial.X : Polynomial W) else 0)
        (outsideOriginalPolynomialEquiv R Unit ι κ (Ideal.Quotient.mk _ p)) := by
  let e := outsideOriginalPolynomialEquiv R Unit ι κ
  let x := assignmentFamilyHorizontalCoordinate R (Unit ⊕ ι) κ F (.inl (Sum.inl ()))
  let hx : e x = X ((), false) := outsideOriginalPolynomialEquiv_X_outside R Unit ι κ () false
  change polyQuotientOfPairEquiv e x hx
    (initialArrangementQuotientEquivCut R ι κ (Ideal.Quotient.mk J (q p))) = _
  rw [initialArrangementQuotientEquivCut_mk]
  exact polyQuotientOfPairEquiv_mk e x hx (Ideal.Quotient.mk _ p)

@[simp]
theorem initialArrangementQuotientEquivPolynomial_X_outside (b : Bool) :
    initialArrangementQuotientEquivPolynomial R ι κ
      (Ideal.Quotient.mk J (q (X (.inl (.inl (), b))))) =
        if b then Polynomial.X else 0 := by
  rw [initialArrangementQuotientEquivPolynomial_mk, outsideOriginalPolynomialEquiv_X_outside,
    aeval_X]

@[simp]
theorem initialArrangementQuotientEquivPolynomial_X_inside (i : ι) (b : Bool) :
    initialArrangementQuotientEquivPolynomial R ι κ
      (Ideal.Quotient.mk J (q (X (.inl (.inr i, b))))) =
        Polynomial.C (originalCoordinates R ι κ (X (i, b))) := by
  rw [initialArrangementQuotientEquivPolynomial_mk, outsideOriginalPolynomialEquiv_X_inside,
    aeval_C]
  rfl

@[simp]
theorem initialArrangementQuotientEquivPolynomial_X_additional (j : κ) (b : Bool) :
    initialArrangementQuotientEquivPolynomial R ι κ
      (Ideal.Quotient.mk J (q (X (.inr (j, b))))) =
        Polynomial.C (additionalCoordinate R ι κ (j, b)) := by
  rw [initialArrangementQuotientEquivPolynomial_mk, outsideOriginalPolynomialEquiv_X_additional,
    aeval_C]
  rfl

end QtSelection.Geometry.Polygraph
