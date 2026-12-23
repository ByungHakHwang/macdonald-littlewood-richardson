import QtSelection.Geometry.Character.OrderedChartScaleOverBase
import QtSelection.Geometry.Punctual.OrderedMatchingSignRepresentation

/-!
# The torus on the ordered matching quotient over a moving base
-/

noncomputable section

open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial Algebra.TensorProduct Character


section OrderedPolynomial

variable {R : Type u} [CommRing R] (n : ℕ) (x y : R) (σ : R →+* R)

/-- Apply the base map to coefficients and scale the ordered variables. -/
def orderedPolynomialScaleOver : OrderedCoordinateRing R n →+* OrderedCoordinateRing R n :=
  (orderedScale x y n).toRingHom.comp (MvPolynomial.map σ)

@[simp]
theorem orderedPolynomialScaleOver_C (r : R) :
    orderedPolynomialScaleOver n x y σ (C r) = C (σ r) := by
  rw [orderedPolynomialScaleOver, RingHom.comp_apply, MvPolynomial.map_C]
  exact (orderedScale x y n).commutes (σ r)

@[simp]
theorem orderedPolynomialScaleOver_X (i : OrderedLabel.{u} n × Bool) :
    orderedPolynomialScaleOver n x y σ (X i) =
      CycleForm.pencilWeights x y i.2 • X i := by
  rw [orderedPolynomialScaleOver, RingHom.comp_apply, MvPolynomial.map_X]
  exact orderedScale_X x y i

end OrderedPolynomial

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]

variable (a b : Kˣ) (σ : R →+* R)

local notation "x" => algebraMap K R (a : K)
local notation "y" => algebraMap K R (b : K)
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
local notation "I" => orderedChartMatchingIdeal K D E L R
local notation "left" => (includeLeft : A →ₐ[R] U)
local notation "right" => (includeRight : B →ₐ[R] U)
local notation "α[" h₁ "]" => orderedChartFiberScaleOver K D R a b σ h₁
local notation "β[" h₂ "]" => orderedChartFiberScaleOver K E R a b σ h₂
local notation "γ[" h₃ "]" => orderedChartFiberScaleOver K L R a b σ h₃
local notation "input" => orderedChartInputEval K D E R
local notation "output" => orderedChartFiberEval K L R
local notation "poly" => orderedPolynomialScaleOver (n + m) x y σ

local instance movingMatchingRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance movingMatchingAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)

/-- The actual ordered input tensor scales semilinearly in its common
coefficient ring. -/
def orderedChartInputScaleOver
    (h₁ : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
      (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom)
    (h₂ : σ.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
      (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a b).toRingHom) :
    U →+* U :=
  Algebra.TensorProduct.mapRingHom σ α[h₁] β[h₂]
    (RingHom.ext (orderedChartFiberScaleOver_algebraMap K D R a b σ h₁))
    (RingHom.ext (orderedChartFiberScaleOver_algebraMap K E R a b σ h₂))

variable {h₁ : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
  (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom}
variable {h₂ : σ.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
  (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a b).toRingHom}
variable {h₃ : σ.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
  (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom}

local notation "s" => orderedChartInputScaleOver K D E R a b σ h₁ h₂

omit [Algebra K R] in
@[simp]
theorem orderedChartInputScaleOver_tmul (u : A) (v : B) :
    s (u ⊗ₜ[R] v) = α[h₁] u ⊗ₜ[R] β[h₂] v :=
  Algebra.TensorProduct.mapRingHom_tmul ..

omit [Algebra K R] in
private theorem inputScale_left (u : A) : s (left u) = left (α[h₁] u) := by
  change s (u ⊗ₜ[R] (1 : B)) = α[h₁] u ⊗ₜ[R] (1 : B)
  rw [orderedChartInputScaleOver_tmul, map_one]

omit [Algebra K R] in
private theorem inputScale_right (v : B) : s (right v) = right (β[h₂] v) := by
  change s ((1 : A) ⊗ₜ[R] v) = (1 : A) ⊗ₜ[R] β[h₂] v
  rw [orderedChartInputScaleOver_tmul, map_one]

omit [Algebra K R] in
@[simp]
theorem orderedChartInputScaleOver_algebraMap (r : R) : s (algebraMap R U r) = algebraMap R U (σ r) := by
  change s (left (algebraMap R A r)) = left (algebraMap R A (σ r))
  rw [inputScale_left, orderedChartFiberScaleOver_algebraMap]

variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

/-- The ordered input evaluation intertwines scaling of the actual input
coefficients and of the common ordered variables. -/
theorem orderedChartInputScaleOver_comp_eval : (s).comp (input).toRingHom = (input).toRingHom.comp poly := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change s (input (C r)) = input (poly (C r))
    rw [orderedPolynomialScaleOver_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      orderedChartInputScaleOver_algebraMap]
  · rintro ⟨i, j⟩
    obtain ⟨i, rfl⟩ := (orderedLabelConsecutiveEquiv.{u} n m).surjective i
    change s (input (X _)) = input (poly (X _))
    rw [orderedPolynomialScaleOver_X, map_smul]
    cases i with
    | inl i =>
      change s (input (X (⟨Fin.castAdd m i.down⟩, j))) =
        CycleForm.pencilWeights x y j • input (X (⟨Fin.castAdd m i.down⟩, j))
      cases j <;> simp only [orderedChartInputEval, orderedPointEval, aeval_X, orderedAppend_castAdd,
        Bool.false_eq_true, ite_false, ite_true, inputScale_left,
        orderedChartFiberScaleOver_coordinate, map_smul]
    | inr i =>
      change s (input (X (⟨Fin.natAdd n i.down⟩, j))) =
        CycleForm.pencilWeights x y j • input (X (⟨Fin.natAdd n i.down⟩, j))
      cases j <;> simp only [orderedChartInputEval, orderedPointEval, aeval_X, orderedAppend_natAdd,
        Bool.false_eq_true, ite_false, ite_true, inputScale_right,
        orderedChartFiberScaleOver_coordinate, map_smul]

theorem orderedChartOutputScaleOver_comp_eval : (γ[h₃]).comp (output).toRingHom =
    (output).toRingHom.comp poly := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change γ[h₃] (output (C r)) = output (poly (C r))
    rw [orderedPolynomialScaleOver_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      orderedChartFiberScaleOver_algebraMap]
  · intro i
    change γ[h₃] (output (X i)) = output (poly (X i))
    rw [orderedPolynomialScaleOver_X, map_smul]
    simpa only [orderedChartFiberEval, aeval_X] using
      orderedChartFiberScaleOver_coordinate K L R a b σ h₃ i

include h₃ in
/-- The actual ordered matching ideal is preserved by simultaneous scaling. -/
theorem orderedChartMatchingIdeal_map_scaleOver_le :
    (I).map s ≤ I := by
  have hker : (RingHom.ker (output).toRingHom).map poly ≤ RingHom.ker (output).toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change output (poly r) = 0
    change output r = 0 at hr
    have hq := DFunLike.congr_fun (orderedChartOutputScaleOver_comp_eval K L R a b σ (h₃ := h₃)) r
    change γ[h₃] (output r) = output (poly r) at hq
    rw [← hq, hr, map_zero]
  unfold orderedChartMatchingIdeal
  rw [Ideal.map_map, orderedChartInputScaleOver_comp_eval, ← Ideal.map_map]
  exact Ideal.map_mono hker

include h₃ in
/-- Simultaneous coordinate scaling on the actual ordered matching quotient. -/
def orderedChartMatchingQuotientScaleOver : (U ⧸ I) →+* (U ⧸ I) :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk I).comp s)
    (fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (orderedChartMatchingIdeal_map_scaleOver_le K D E L R a b σ (h₁ := h₁) (h₂ := h₂)
        (h₃ := h₃) (Ideal.mem_map_of_mem s hr)))

@[simp]
theorem orderedChartMatchingQuotientScaleOver_mk (u : U) :
    orderedChartMatchingQuotientScaleOver K D E L R a b σ (h₁ := h₁) (h₂ := h₂)
      (h₃ := h₃) (Ideal.Quotient.mk I u) = Ideal.Quotient.mk I (s u) := rfl

end QtSelection.Geometry.MonomialChart.Atlas
