import QtSelection.Geometry.Polygraph.HomogeneousComponents
import QtSelection.Geometry.Polygraph.InitialBasis

/-!
# Homogeneous representatives of the first quotient basis
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι] [Fintype κ]

local notation "P" => AmbientRing R ι κ
local notation "Plarge" => AmbientRing R (Unit ⊕ ι) κ
local notation "W" => CoordinateRing R ι κ
local notation "J" => initialArrangementIdeal R ι κ

private def retainedVariable : ((ι × Bool) ⊕ (κ × Bool)) → (((Unit ⊕ ι) × Bool) ⊕ (κ × Bool)) :=
  Sum.map (fun v ↦ (Sum.inr v.1, v.2)) id

private theorem initialArrangementQuotientEquivPolynomial_mk_rename_retainedVariable
    (p : P) :
    initialArrangementQuotientEquivPolynomial R ι κ (Ideal.Quotient.mk J
        (Ideal.Quotient.mk (relations R (Unit ⊕ ι) κ) (rename (retainedVariable ι κ) p))) =
      Polynomial.C (Ideal.Quotient.mk (relations R ι κ) p) := by
  let f := (initialArrangementPolynomialMap R ι κ).comp
        ((Ideal.Quotient.mkₐ R (relations R (Unit ⊕ ι) κ)).comp (rename (retainedVariable ι κ)))
  let g := (IsScalarTower.toAlgHom R W (Polynomial W)).comp (Ideal.Quotient.mkₐ R (relations R ι κ))
  have h : f = g := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i, b⟩ | ⟨j, b⟩)
    · change initialArrangementQuotientEquivPolynomial R ι κ (Ideal.Quotient.mk J
          (Ideal.Quotient.mk (relations R (Unit ⊕ ι) κ) (rename (retainedVariable ι κ) (X (.inl (i, b)))))) =
          Polynomial.C (Ideal.Quotient.mk (relations R ι κ) (X (.inl (i, b))))
      rw [rename_X]
      have hs : originalCoordinates R ι κ (X (i, b)) =
          Ideal.Quotient.mk (relations R ι κ) (X (.inl (i, b))) := by
        simp [originalCoordinates]
      rw [← hs]
      exact initialArrangementQuotientEquivPolynomial_X_inside R ι κ i b
    · change initialArrangementQuotientEquivPolynomial R ι κ (Ideal.Quotient.mk J
          (Ideal.Quotient.mk (relations R (Unit ⊕ ι) κ) (rename (retainedVariable ι κ) (X (.inr (j, b)))))) =
          Polynomial.C (Ideal.Quotient.mk (relations R ι κ) (X (.inr (j, b))))
      rw [rename_X]
      exact initialArrangementQuotientEquivPolynomial_X_additional R ι κ j b
  exact DFunLike.congr_fun h p

/-- In the first common-basis step the constant lift of every homogeneous
basis vector has a representative in the same weighted degree. -/
theorem initialArrangementBasis_exists_homogeneousRepresentative
    {β D : Type*} [AddCommMonoid D] [DecidableEq D] (w : Bool → D) (d : D)
    (b : Module.Basis β (VerticalRing R ι) W) (i : β)
    (hb : coordinateRingHomogeneousComponent R ι κ w d (b i) = b i) :
    ∃ p : Plarge, p.IsWeightedHomogeneous (ambientAxisWeight (Unit ⊕ ι) κ w) d ∧
      Ideal.Quotient.mk J (Ideal.Quotient.mk (relations R (Unit ⊕ ι) κ) p) =
        initialArrangementBasis R ι κ b i := by
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (b i)
  let p₀ := weightedHomogeneousComponent (ambientAxisWeight ι κ w) d q
  have hp₀ : Ideal.Quotient.mk (relations R ι κ) p₀ = b i := by
    change Ideal.Quotient.mk (relations R ι κ)
      (weightedHomogeneousComponent (ambientAxisWeight ι κ w) d q) = _
    rw [← coordinateRingHomogeneousComponent_mk, hq]
    exact hb
  refine ⟨rename (retainedVariable ι κ) p₀, ?_, ?_⟩
  · have hweight : ambientAxisWeight (Unit ⊕ ι) κ w ∘ retainedVariable ι κ =
        ambientAxisWeight ι κ w := by
      funext z
      cases z <;> rfl
    have he : weightedHomogeneousComponent (ambientAxisWeight (Unit ⊕ ι) κ w) d
        (rename (retainedVariable ι κ) p₀) = rename (retainedVariable ι κ) p₀ := by
      rw [weightedHomogeneousComponent_rename, hweight,
          weightedHomogeneousComponent_eq_self (weightedHomogeneousComponent_isWeightedHomogeneous d q)]
    rw [← he]
    exact weightedHomogeneousComponent_isWeightedHomogeneous d _
  · apply (initialArrangementQuotientEquivPolynomial R ι κ).injective
    rw [initialArrangementQuotientEquivPolynomial_mk_rename_retainedVariable,
      initialArrangementQuotientEquivPolynomial_basis, hp₀]

end QtSelection.Geometry.Polygraph
