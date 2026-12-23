import Mathlib.LinearAlgebra.Trace
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedFrameTransition
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicGauge

/-!
# Conjugation of the line-preserving algebra on nested chart overlaps
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart MonomialChart.Representable

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Express endomorphism conjugation in the coordinate matrices of two frames. -/
def matrixFrameConjugation (u : (ι → R) ≃ₗ[R] (κ → R)) :
    Matrix ι ι R ≃ₐ[R] Matrix κ κ R :=
  Matrix.toLinAlgEquiv'.trans ((u.conjAlgEquiv R).trans LinearMap.toMatrixAlgEquiv')

theorem matrixFrameConjugation_mulVec (u : (ι → R) ≃ₗ[R] (κ → R))
    (M : Matrix ι ι R) (z : ι → R) :
    matrixFrameConjugation u M *ᵥ u z = u (M *ᵥ z) := by
  rw [← Matrix.toLinAlgEquiv'_apply]
  change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv'
    (u.conjAlgEquiv R (Matrix.toLinAlgEquiv' M))) (u z) = _
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', LinearEquiv.conjAlgEquiv_apply]
  change u (M *ᵥ u.symm (u z)) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem trace_toLinAlgEquiv' (M : Matrix ι ι R) :
    LinearMap.trace R (ι → R) (Matrix.toLinAlgEquiv' M) = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R ι)]
  change (LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' M)).trace = _
  rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']

theorem matrixFrameConjugation_trace (u : (ι → R) ≃ₗ[R] (κ → R)) (M : Matrix ι ι R) :
    (matrixFrameConjugation u M).trace = M.trace := by
  rw [← trace_toLinAlgEquiv', ← trace_toLinAlgEquiv' M]
  change LinearMap.trace R (κ → R) (Matrix.toLinAlgEquiv'
    (LinearMap.toMatrixAlgEquiv' (u.conjAlgEquiv R (Matrix.toLinAlgEquiv' M)))) = _
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  exact LinearMap.trace_conj' _ _

local notation "Line[" index "]" => LinearMap.ker (quotientVector (R := R) (ι := index))
local notation "Par[" index "]" => linePreserving (R := R) (ι := index)

private theorem mem_linePreserving_iff_stabilizes (M : Matrix (Option ι) (Option ι) R) :
    M ∈ Par[ι] ↔ ∀ z ∈ Line[ι], M *ᵥ z ∈ Line[ι] := by
  constructor
  · intro h z hz
    rw [LinearMap.mem_ker] at hz ⊢
    rw [← quotientMatrix_mulVec (⟨M, h⟩ : Par[ι]), hz, Matrix.mulVec_zero]
  · intro h
    apply (mem_linePreserving_iff _).2
    intro i
    have hz : (Pi.single none (1 : R) : Option ι → R) ∈ Line[ι] := by
      rw [LinearMap.mem_ker]
      funext j
      simp
    have hcol := congrFun (LinearMap.mem_ker.mp (h _ hz)) i
    rw [Matrix.mulVec_single_one] at hcol
    exact hcol

private theorem matrixFrameConjugation_mem_iff
    (u : (Option ι → R) ≃ₗ[R] (Option κ → R))
    (hu : ∀ z, u z ∈ Line[κ] ↔ z ∈ Line[ι])
    (M : Matrix (Option ι) (Option ι) R) :
    matrixFrameConjugation u M ∈ Par[κ] ↔ M ∈ Par[ι] := by
  rw [mem_linePreserving_iff_stabilizes, mem_linePreserving_iff_stabilizes]
  constructor
  · intro h z hz
    apply (hu _).mp
    rw [← matrixFrameConjugation_mulVec]
    exact h _ ((hu z).2 hz)
  · intro h z hz
    obtain ⟨v, rfl⟩ := u.surjective z
    rw [matrixFrameConjugation_mulVec]
    exact (hu _).2 (h v ((hu v).1 hz))

variable {e : Option ι → ℕ × ℕ} {d : Option κ → ℕ × ℕ}
  (P : AdaptedNestedPoint R e) (Q : AdaptedNestedPoint R d)

local notation "bigIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint P))
local notation "smallIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint P))

variable (h : bigIdeal[P] = bigIdeal[Q]) (k : smallIdeal[P] = smallIdeal[Q])

/-- An overlap identifies the two algebras of endomorphisms that preserve
the residual line. -/
def adaptedFrameConjugation : Par[ι] ≃ₐ[R] Par[κ] := by
  let u := adaptedFrameTransition P Q h
  let f := matrixFrameConjugation u
  refine (f.subalgebraMap Par[ι]).trans (Subalgebra.equivOfEq _ _ ?_)
  refine Subalgebra.ext fun M ↦ ?_
  constructor
  · rintro ⟨N, hN, rfl⟩
    exact (matrixFrameConjugation_mem_iff u
      (adaptedFrameTransition_mem_coordinateLine P Q h k) N).2 hN
  · intro hM
    obtain ⟨N, rfl⟩ := f.surjective M
    exact ⟨N, (matrixFrameConjugation_mem_iff u
      (adaptedFrameTransition_mem_coordinateLine P Q h k) N).1 hM, rfl⟩

@[simp] theorem adaptedFrameConjugation_val (M : Par[ι]) :
    (adaptedFrameConjugation P Q h k M).val =
      matrixFrameConjugation (adaptedFrameTransition P Q h) M.val := rfl

theorem adaptedFrameConjugation_mulVec (M : Par[ι]) (z : Option ι → R) :
    (adaptedFrameConjugation P Q h k M).val *ᵥ adaptedFrameTransition P Q h z =
      adaptedFrameTransition P Q h (M.val *ᵥ z) :=
  matrixFrameConjugation_mulVec (adaptedFrameTransition P Q h) M.val z

@[simp] theorem adaptedFrameConjugation_x :
    adaptedFrameConjugation P Q h k P.x = Q.x := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨v, hv⟩ := (adaptedFrameTransition P Q h).surjective (Pi.single j 1)
  rw [← hv, adaptedFrameConjugation_mulVec, adaptedFrameTransition_x]

@[simp] theorem adaptedFrameConjugation_y :
    adaptedFrameConjugation P Q h k P.y = Q.y := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨v, hv⟩ := (adaptedFrameTransition P Q h).surjective (Pi.single j 1)
  rw [← hv, adaptedFrameConjugation_mulVec, adaptedFrameTransition_y]

@[simp] theorem adaptedFrameConjugation_trace (M : Par[ι]) :
    (adaptedFrameConjugation P Q h k M).val.trace = M.val.trace := by
  rw [adaptedFrameConjugation_val, matrixFrameConjugation_trace]

/-- The conjugation on the larger algebra induces conjugation on the quotient
by the residual line. -/
theorem quotientMatrix_adaptedFrameConjugation (M : Par[ι]) :
    quotientMatrix (adaptedFrameConjugation P Q h k M) =
      matrixFrameConjugation (adaptedSmallFrameTransition P Q k) (quotientMatrix M) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨v, hv⟩ := (adaptedSmallFrameTransition P Q k).surjective (Pi.single j 1)
  let z : Option ι → R := fun i ↦ i.elim 0 v
  have hz : quotientVector z = v := rfl
  rw [← hv, ← hz, ← quotientVector_adaptedFrameTransition P Q h k z,
    quotientMatrix_mulVec, adaptedFrameConjugation_mulVec,
    quotientVector_adaptedFrameTransition P Q h k (M.val *ᵥ z),
    quotientVector_adaptedFrameTransition P Q h k z, matrixFrameConjugation_mulVec,
    quotientMatrix_mulVec]

/-- The linearized commutator is covariant under an adapted change of frame. -/
theorem lineMoment_adaptedFrameConjugation (C D : Par[ι]) :
    lineMoment Q.x Q.y
      (adaptedFrameConjugation P Q h k C, adaptedFrameConjugation P Q h k D) =
      matrixFrameConjugation (adaptedFrameTransition P Q h) (lineMoment P.x P.y (C, D)) := by
  have hx := congrArg Subtype.val (adaptedFrameConjugation_x P Q h k)
  have hy := congrArg Subtype.val (adaptedFrameConjugation_y P Q h k)
  rw [lineMoment_apply_formula, lineMoment_apply_formula, ← hx, ← hy]
  simp only [adaptedFrameConjugation_val, map_add, map_sub, map_mul]

/-- Infinitesimal gauge directions are covariant under an adapted change of frame. -/
theorem lineFramedGaugeLinear_adaptedFrameConjugation (H : Par[ι]) :
    let a := adaptedFrameConjugation P Q h k
    let u := adaptedFrameTransition P Q h
    let v := lineFramedGaugeLinear P.x P.y P.commute P.vector H
    let v' := lineFramedGaugeLinear Q.x Q.y Q.commute Q.vector (a H)
    (v'.1.val, v'.2) = ((a v.1.val.1, a v.1.val.2), u v.2) := by
  have hv := lineFramedGaugeLinear_apply P.x P.y P.commute P.vector H
  have hw := lineFramedGaugeLinear_apply Q.x Q.y Q.commute Q.vector
    (adaptedFrameConjugation P Q h k H)
  have hv₁ := congrArg Prod.fst hv
  have hv₂ := congrArg Prod.snd hv
  dsimp only at hv₁ hv₂ ⊢
  rw [hw, hv₁, hv₂]
  simp only [map_sub, map_mul, adaptedFrameConjugation_x,
    adaptedFrameConjugation_y]
  rw [← adaptedFrameTransition_vector P Q h, adaptedFrameConjugation_mulVec]

end QtSelection.Geometry.NestedCommutator
