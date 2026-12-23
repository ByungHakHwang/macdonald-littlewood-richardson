import QtSelection.Geometry.Character.OrderedTripleChartKoszulRelabel
import QtSelection.Geometry.Character.OrderedTripleChartKoszulScale
import QtSelection.Geometry.Character.OrderedMatchingSignScale

/-!
# The ordered Koszul quotient and the matching quotient agree equivariantly
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Koszul

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "U" => A ⊗[R] B
local notation "T" => U ⊗[R] C
local notation "c" => isospectralTripleHilbertChart K D E L R hn hm h
local notation "e" => orderedUnionTripleChartEquation K hn hm h (c)
local notation "I" => Ideal.span (Set.range (finEquations e))
local notation "J" => orderedUnionTripleChartIdeal K hn hm h (c)
local notation "P" => orderedChartMatchingIdeal K D E L R
local notation "τ" => orderedTripleChartScaleEquiv K R a b σ D E L h₁ h₂ h₃
set_option hygiene true

variable (K : Type) [Field K] [CharZero K] {n m : ℕ}
variable (D : FerrersIndex.{0} n) (E : FerrersIndex.{0} m) (L : FerrersIndex.{0} (n + m))
variable (R : Type) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local instance orderedTripleMatchingInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleMatchingInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance orderedTripleMatchingRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleMatchingAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := U) («B» := C)

theorem orderedTripleChartEquationIdeal_eq : I = J := by
  rw [orderedUnionTripleChartIdeal_eq_span_equations]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.down, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨ULift.up i, rfl⟩

/-- The quotient resolved by the actual ordered chart Koszul complex is
canonically the matching quotient of the input chart. -/
def orderedTripleMatchingQuotientEquiv : (T ⧸ I) ≃ₐ[R] (U ⧸ P) :=
  (Ideal.quotientEquivAlgOfEq R (orderedTripleChartEquationIdeal_eq K D E L R hn hm h)).trans
    (orderedUnionTripleHilbertChartQuotientEquiv K D E L R hn hm h)

local notation "q" => orderedTripleMatchingQuotientEquiv K D E L R hn hm h

@[simp]
theorem orderedTripleMatchingQuotientEquiv_symm_mk (u : U) :
    (q).symm (Ideal.Quotient.mk P u) = Ideal.Quotient.mk I (u ⊗ₜ[R] (1 : C)) := by
  change (Ideal.quotientEquivAlgOfEq R (orderedTripleChartEquationIdeal_eq K D E L R hn hm h)).symm
    ((orderedUnionTripleHilbertChartQuotientEquiv K D E L R hn hm h).symm
      (Ideal.Quotient.mk P u)) = _
  rw [orderedUnionTripleHilbertChartQuotientEquiv_symm_input]
  rfl

/-- The chart comparison carries simultaneous Koszul relabelling to the
actual block relabelling of the matching quotient. -/
theorem orderedTripleMatchingQuotientEquiv_relabel (g : OrderedMatchingPerm.{0} n m)
    (x : restrictedQuotient R e) :
    q (restrictedQuotientRelabel R e (orderedTripleChartRelabel K D E L R hn hm h g).toAlgHom
      (orderedTripleChartKoszulPerm g) (orderedTripleChartRelabel_finEquations K D E L R hn hm h g) x) =
    orderedChartMatchingQuotientRelabel K D E L R hn hm g (q x) := by
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (q x)
  have hx := congrArg ((q).symm) hu
  rw [AlgEquiv.symm_apply_apply, orderedTripleMatchingQuotientEquiv_symm_mk] at hx
  rw [← hu, ← hx, orderedChartMatchingQuotientRelabel_mk]
  apply (q).symm.injective
  rw [AlgEquiv.symm_apply_apply, orderedTripleMatchingQuotientEquiv_symm_mk]
  change Ideal.Quotient.mk I (orderedTripleChartRelabel K D E L R hn hm h g (u ⊗ₜ[R] (1 : C))) = _
  simp [orderedTripleChartRelabel]

variable (a b : Kˣ) (σ : R ≃ₐ[K] R)
variable
  (h₁ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom)
  (h₂ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
    (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a b).toRingHom)
  (h₃ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom)

set_option maxHeartbeats 1900000 in
/-- The chart comparison carries the semilinear Koszul augmentation action
to simultaneous geometric scaling of the matching quotient. -/
theorem orderedTripleMatchingQuotientEquiv_scale (x : restrictedQuotient R e) :
    let hBase := orderedTripleChartScaleEquiv_comp_algebraMap K D E L R a b σ h₁ h₂ h₃
    let hi := orderedTripleChartScaleEquiv_equationIdeal_le K D E L R hn hm h a b σ h₁ h₂ h₃
    q (scalarEquationQuotientAutomorphism σ.toRingEquiv (τ) hBase e hi x) =
      orderedChartMatchingQuotientScaleOver K D E L R a b σ.toRingHom
        (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (q x) := by
  dsimp only
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (q x)
  have hx := congrArg ((q).symm) hu
  rw [AlgEquiv.symm_apply_apply, orderedTripleMatchingQuotientEquiv_symm_mk] at hx
  rw [← hu, ← hx, orderedChartMatchingQuotientScaleOver_mk]
  apply (q).symm.injective
  rw [AlgEquiv.symm_apply_apply, orderedTripleMatchingQuotientEquiv_symm_mk,
    scalarEquationQuotientAutomorphism_mk]
  change Ideal.Quotient.mk I
    (orderedTripleChartScaleOver K D E L R a b σ.toRingHom h₁ h₂ h₃ (u ⊗ₜ[R] (1 : C))) = _
  rw [orderedTripleChartScaleOver_tmul, map_one]

end QtSelection.Geometry.MonomialChart.Atlas
