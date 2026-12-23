import QtSelection.Algebra.PolynomialExtensionBasis
import QtSelection.Geometry.Polygraph.CoordinateAxes
import QtSelection.Geometry.Polygraph.InitialCommonIdeal

/-!
# The basis of the initial arrangement quotient
-/

noncomputable section

open MvPolynomial
open scoped QtSelection.Algebra

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι] [Fintype κ]

local notation "V" => VerticalRing R ι
local notation "Vlarge" => VerticalRing R (Unit ⊕ ι)
local notation "A" => CoordinateRing R (Unit ⊕ ι) κ
local notation "W" => CoordinateRing R ι κ
local notation "J" => initialArrangementIdeal R ι κ
local notation "Q" => (A ⧸ J)
local notation "smallVertical" => verticalCoordinates R ι κ
local notation "largeVertical" => verticalCoordinates R (Unit ⊕ ι) κ

/-- The new vertical coefficient ring is the polynomial extension of the old
coefficient ring by the distinguished original vertical coordinate. -/
def initialVerticalRingEquiv : Vlarge ≃ₐ[R] MvPolynomial Unit V :=
  sumAlgEquiv R Unit ι

private def initialArrangementQuotientEquivMvPolynomial :
    Q ≃ₐ[R] MvPolynomial Unit W :=
  (initialArrangementQuotientEquivPolynomial R ι κ).trans
    ((MvPolynomial.uniqueAlgEquiv W Unit).symm.restrictScalars R)

private theorem initialArrangementQuotientEquivMvPolynomial_vertical :
    (initialArrangementQuotientEquivMvPolynomial R ι κ).toAlgHom.comp
        ((Ideal.Quotient.mkₐ R J).comp largeVertical) =
      (MvPolynomial.mapAlgHom smallVertical).comp (initialVerticalRingEquiv R ι).toAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  apply (MvPolynomial.uniqueAlgEquiv W Unit).injective
  change MvPolynomial.uniqueAlgEquiv W Unit ((MvPolynomial.uniqueAlgEquiv W Unit).symm
    (initialArrangementQuotientEquivPolynomial R ι κ
      (Ideal.Quotient.mk J (largeVertical (X i))))) =
    MvPolynomial.uniqueAlgEquiv W Unit
      (MvPolynomial.map (smallVertical).toRingHom (initialVerticalRingEquiv R ι (X i)))
  rw [AlgEquiv.apply_symm_apply]
  have hi : largeVertical (X i) = Ideal.Quotient.mk _ (X (.inl (i, true))) := by
    simp [verticalCoordinates, originalCoordinates]
  rw [hi]
  cases i with
  | inl u =>
    cases u
    rw [initialArrangementQuotientEquivPolynomial_X_outside,
      initialVerticalRingEquiv, sumAlgEquiv_X_inl, map_X]
    simp [MvPolynomial.uniqueAlgEquiv_apply]
  | inr i =>
    rw [initialArrangementQuotientEquivPolynomial_X_inside,
      initialVerticalRingEquiv, sumAlgEquiv_X_inr, map_C]
    simp [MvPolynomial.uniqueAlgEquiv_apply, verticalCoordinates]

local instance initialVerticalRingHomInvPair :
    RingHomInvPair (initialVerticalRingEquiv R ι).toRingEquiv.toRingHom
      (initialVerticalRingEquiv R ι).toRingEquiv.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (initialVerticalRingEquiv R ι).toRingEquiv

local instance initialVerticalRingHomInvPairSymm :
    RingHomInvPair (initialVerticalRingEquiv R ι).toRingEquiv.symm.toRingHom
      (initialVerticalRingEquiv R ι).toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv (initialVerticalRingEquiv R ι).toRingEquiv.symm

/-- The initial quotient equivalence is semilinear for the actual map of
vertical coefficient rings. -/
def initialArrangementQuotientSemilinear :
    Q ≃ₛₗ[(initialVerticalRingEquiv R ι).toRingEquiv.toRingHom] MvPolynomial Unit W where
  toAddEquiv := (initialArrangementQuotientEquivMvPolynomial R ι κ).toAddEquiv
  map_smul' v p := by
    simp only [Algebra.smul_def]
    change initialArrangementQuotientEquivMvPolynomial R ι κ
        (Ideal.Quotient.mk J (largeVertical v) * p) =
      MvPolynomial.map (algebraMap V W) (initialVerticalRingEquiv R ι v) *
        initialArrangementQuotientEquivMvPolynomial R ι κ p
    rw [map_mul]
    congr 1
    exact DFunLike.congr_fun (initialArrangementQuotientEquivMvPolynomial_vertical R ι κ) v

variable {β : Type*}

/-- The smaller polygraph basis gives a basis of the actual initial quotient
over all original vertical coordinates. -/
def initialArrangementBasis (b : Module.Basis β V W) : Module.Basis β Vlarge Q := by
  let e := (initialVerticalRingEquiv R ι).toRingEquiv
  let f : Q ≃ₛₗ[e.toRingHom] MvPolynomial Unit W := initialArrangementQuotientSemilinear R ι κ
  let B := QtSelection.Algebra.polynomialExtensionBasis (σ := Unit) b
  have hInd : LinearIndependent Vlarge (f.symm ∘ B) :=
    B.linearIndependent.map_of_surjective_injectiveₛ e.symm f.symm.toAddEquiv.toAddMonoidHom
      e.symm.surjective f.symm.injective f.symm.map_smul'
  refine Module.Basis.mk hInd ?_
  let : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  rw [Set.range_comp]
  have he := Submodule.map_span f.symm.toLinearMap (Set.range B)
  rw [B.span_eq] at he
  calc
    (⊤ : Submodule Vlarge Q) ≤
        (⊤ : Submodule (MvPolynomial Unit V) (MvPolynomial Unit W)).map f.symm.toLinearMap := by
      intro x _
      exact ⟨f x, Submodule.mem_top, f.symm_apply_apply x⟩
    _ = _ := he

@[simp]
theorem initialArrangementQuotientSemilinear_basis (b : Module.Basis β V W) (i : β) :
    initialArrangementQuotientSemilinear R ι κ (initialArrangementBasis R ι κ b i) =
      (C (b i) : MvPolynomial Unit W) := by
  let f := initialArrangementQuotientSemilinear R ι κ
  let B := QtSelection.Algebra.polynomialExtensionBasis (σ := Unit) b
  have h : initialArrangementBasis R ι κ b i = f.symm (B i) := by
    unfold initialArrangementBasis
    dsimp only
    exact Module.Basis.mk_apply _ _ i
  change f (initialArrangementBasis R ι κ b i) = _
  rw [h, LinearEquiv.apply_symm_apply]
  exact QtSelection.Algebra.polynomialExtensionBasis_apply b i

@[simp]
theorem initialArrangementQuotientEquivPolynomial_basis (b : Module.Basis β V W) (i : β) :
    initialArrangementQuotientEquivPolynomial R ι κ (initialArrangementBasis R ι κ b i) =
      Polynomial.C (b i) := by
  let e := MvPolynomial.uniqueAlgEquiv W Unit
  have h := congrArg e (initialArrangementQuotientSemilinear_basis R ι κ b i)
  change e (e.symm (initialArrangementQuotientEquivPolynomial R ι κ
    (initialArrangementBasis R ι κ b i))) = e (MvPolynomial.C (b i)) at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.trans (e.commutes (b i))

variable (m : ℕ) (original : Finset ι) (added : Finset κ)

local notation "distinguished" => (Sum.inl () : Unit ⊕ ι)
local notation "incl" => (Function.Embedding.inr : ι ↪ Unit ⊕ ι)
local notation "I" => arrangementIdeal R ι κ (m - 1) original added
local notation "Ilarge" =>
  commonArrangementIdeal m 1 (insert distinguished (original.map incl)) {distinguished}
    added Finset.univ R
local notation "IQ" => Ideal.map (Ideal.Quotient.mk J) Ilarge

private theorem map_initialArrangementQuotientEquivMvPolynomial_IQ :
    Ideal.map (initialArrangementQuotientEquivMvPolynomial R ι κ).toRingHom IQ =
      Ideal.map (C : W →+* MvPolynomial Unit W) I := by
  let e := initialArrangementQuotientEquivPolynomial R ι κ
  let f := (MvPolynomial.uniqueAlgEquiv W Unit).symm
  have hFactor : (initialArrangementQuotientEquivMvPolynomial R ι κ).toRingHom =
      f.toRingHom.comp e.toRingHom := rfl
  have hMap : e.toRingHom.comp (Ideal.Quotient.mk J) =
      (initialArrangementPolynomialMap R ι κ).toRingHom := rfl
  have hC : f.toRingHom.comp Polynomial.C = (C : W →+* MvPolynomial Unit W) := by
    apply DFunLike.ext
    intro w
    exact f.commutes w
  rw [hFactor, ← Ideal.map_map, Ideal.map_map (f := Ideal.Quotient.mk J), hMap,
    map_initialArrangementPolynomialMap_commonArrangementIdeal, Ideal.map_map, hC]

/-- A common basis of the smaller arrangement ideals gives the corresponding
common basis of their reduced intersections in the actual initial quotient. -/
theorem initialArrangementBasis_spans_commonArrangement
    (b : Module.Basis β V W) (s : Set β)
    (hI : (I : Submodule W W).restrictScalars V = Submodule.span V (b '' s)) :
    (IQ : Submodule Q Q).restrictScalars Vlarge =
      Submodule.span Vlarge ((initialArrangementBasis R ι κ b) '' s) := by
  let f := initialArrangementQuotientSemilinear R ι κ
  let e := initialArrangementQuotientEquivMvPolynomial R ι κ
  have hComp : ((IQ : Submodule Q Q).restrictScalars Vlarge).map f.toLinearMap =
      (Ideal.map e.toRingHom IQ).restrictScalars (MvPolynomial Unit V) := by
    ext p
    rw [Submodule.mem_map]
    change (∃ q : Q, q ∈ IQ ∧ f q = p) ↔ p ∈ Ideal.map e.toRingHom IQ
    exact (Ideal.mem_map_iff_of_surjective e.toRingHom (show Function.Surjective e.toRingHom from
      e.surjective)).symm
  apply Submodule.map_injective_of_injective f.injective
  rw [hComp, map_initialArrangementQuotientEquivMvPolynomial_IQ,
    QtSelection.Algebra.map_C_restrictScalars_eq_span_polynomialExtensionBasis b _ s hI,
    Submodule.map_span, Set.image_image]
  congr 1
  apply Set.image_congr
  intro i _
  rw [QtSelection.Algebra.polynomialExtensionBasis_apply]
  exact (initialArrangementQuotientSemilinear_basis R ι κ b i).symm

end QtSelection.Geometry.Polygraph
