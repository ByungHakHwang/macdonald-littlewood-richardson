import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Dehomogenization of the standard projective charts
-/

noncomputable section

namespace QtSelection.Geometry.AffineFamily

open MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem eval₂Hom_mul_of_isHomogeneous {K S ι : Type*} [CommSemiring K] [CommSemiring S]
    (f : K →+* S) (v : ι → S) (t : S) {p : MvPolynomial ι K} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    eval₂Hom f (fun i ↦ v i * t) p = eval₂Hom f v p * t ^ n := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.sum_mul, eval₂Hom_monomial]
  apply Finset.sum_congr rfl
  intro d hd
  have hn : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_apply, hn, mul_assoc]

section StandardChart

variable (K : Type*) {ι : Type*} [CommRing K] [DecidableEq ι] (j : ι)

local notation "P" => MvPolynomial ι K
local notation "Q" => MvPolynomial {i : ι // i ≠ j} K
local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι K
local notation "xj" => (X j : P)
local notation "H" => HomogeneousLocalization.Away 𝒜 xj
local notation "L" => Localization.Away xj

/-- Substitute one for the distinguished homogeneous coordinate. -/
def projectiveDehomogenizingEval : P →+* Q :=
  eval₂Hom C fun i ↦ if h : i = j then 1 else X ⟨i, h⟩

@[simp]
theorem projectiveDehomogenizingEval_C (a : K) :
    projectiveDehomogenizingEval K j (C a) = C a := eval₂Hom_C _ _ _

@[simp]
theorem projectiveDehomogenizingEval_X_self :
    projectiveDehomogenizingEval K j (X j) = 1 := by
  simp [projectiveDehomogenizingEval]

@[simp]
theorem projectiveDehomogenizingEval_X_ne (i : {i : ι // i ≠ j}) :
    projectiveDehomogenizingEval K j (X i.val) = X i := by
  simp [projectiveDehomogenizingEval, i.property]

private theorem projectiveDehomogenizingEval_mul_one :
    projectiveDehomogenizingEval K j xj * (1 : Q) = 1 := by simp

omit [DecidableEq ι] in
theorem projectiveCoordinate_mem_degreeOne : xj ∈ 𝒜 1 :=
  (mem_homogeneousSubmodule 1 xj).2 (isHomogeneous_X K j)

/-- Dehomogenization on the homogeneous localization away from (X_j). -/
def projectiveDehomogenization : H →+* Q :=
  (Localization.awayLift (projectiveDehomogenizingEval K j) xj
    (isUnit_iff_exists_inv.mpr ⟨1, projectiveDehomogenizingEval_mul_one K j⟩)).comp (algebraMap H L)

/-- On a fraction with homogeneous numerator the distinguished coordinate
is set to one in the numerator and the denominator disappears. -/
@[simp]
theorem projectiveDehomogenization_mk (n : ℕ) (p : P) (hp : p ∈ 𝒜 (n • (1 : ℕ))) :
    projectiveDehomogenization K j
        (HomogeneousLocalization.Away.mk 𝒜 (projectiveCoordinate_mem_degreeOne K j) n p hp) =
      projectiveDehomogenizingEval K j p := by
  simp only [projectiveDehomogenization, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  rw [Localization.awayLift_mk (projectiveDehomogenizingEval K j) xj p 1
      (projectiveDehomogenizingEval_mul_one K j) n, one_pow, mul_one]

omit [DecidableEq ι] in
/-- The ratio (X_i/X_j) as an element of the homogeneous localization. -/
def projectiveCoordinateRatio (i : ι) : H :=
  HomogeneousLocalization.Away.mk 𝒜 (projectiveCoordinate_mem_degreeOne K j) 1 (X i)
    (by simpa only [one_nsmul] using projectiveCoordinate_mem_degreeOne K i)

@[simp]
theorem projectiveDehomogenization_ratio (i : {i : ι // i ≠ j}) :
    projectiveDehomogenization K j (projectiveCoordinateRatio K j i.val) = X i := by
  rw [projectiveCoordinateRatio, projectiveDehomogenization_mk, projectiveDehomogenizingEval_X_ne]

omit [DecidableEq ι] in
/-- A constant embedded as a homogeneous fraction of degree zero. -/
def projectiveChartConstant (a : K) : H :=
  HomogeneousLocalization.Away.mk 𝒜 (projectiveCoordinate_mem_degreeOne K j) 0 (C a)
    (by simp)

@[simp]
theorem projectiveDehomogenization_constant (a : K) :
    projectiveDehomogenization K j (projectiveChartConstant K j a) = (C a : Q) := by
  rw [projectiveChartConstant, projectiveDehomogenization_mk, projectiveDehomogenizingEval_C]

private def ratioEvaluation : Q →+* L :=
  eval₂Hom ((algebraMap P L).comp C) fun i ↦
    algebraMap P L (X i.val) * IsLocalization.Away.invSelf xj

private theorem ratioEvaluation_comp_dehomogenizingEval :
    (ratioEvaluation K j).comp (projectiveDehomogenizingEval K j) =
      eval₂Hom ((algebraMap P L).comp C) (fun i ↦
        algebraMap P L (X i) * IsLocalization.Away.invSelf xj) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [ratioEvaluation]
  · intro i
    by_cases h : i = j
    · subst i
      simp
    · change ratioEvaluation K j (projectiveDehomogenizingEval K j (X (⟨i, h⟩ : {i : ι // i ≠ j}).val)) = _
      rw [projectiveDehomogenizingEval_X_ne]
      simp [ratioEvaluation]

omit [DecidableEq ι] in
private theorem eval₂Hom_algebraMap_X :
    eval₂Hom ((algebraMap P L).comp C) (fun i ↦ algebraMap P L (X i)) = algebraMap P L := by
  apply MvPolynomial.ringHom_ext <;> simp

private theorem ratioEvaluation_comp_dehomogenization :
    (ratioEvaluation K j).comp (projectiveDehomogenization K j) = algebraMap H L := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective 𝒜 (projectiveCoordinate_mem_degreeOne K j) z
  rw [RingHom.comp_apply, projectiveDehomogenization_mk,
    ← RingHom.comp_apply, ratioEvaluation_comp_dehomogenizingEval]
  have hp' : p.IsHomogeneous n := by simp at hp; exact hp
  rw [eval₂Hom_mul_of_isHomogeneous _ _ _ hp', eval₂Hom_algebraMap_X,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk']
  refine IsLocalization.eq_mk'_iff_mul_eq.mpr ?_
  change algebraMap P L p * IsLocalization.Away.invSelf xj ^ n *
      algebraMap P L (xj ^ n) = algebraMap P L p
  rw [map_pow, mul_assoc, mul_comm (IsLocalization.Away.invSelf xj ^ n), ← mul_pow,
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

theorem projectiveDehomogenization_injective :
    Function.Injective (projectiveDehomogenization K j) := by
  intro a b h
  apply HomogeneousLocalization.val_injective (Submonoid.powers xj)
  have h' := congrArg (ratioEvaluation K j) h
  change ((ratioEvaluation K j).comp (projectiveDehomogenization K j)) a =
    ((ratioEvaluation K j).comp (projectiveDehomogenization K j)) b at h'
  rw [ratioEvaluation_comp_dehomogenization] at h'
  exact h'

theorem projectiveDehomogenization_surjective :
    Function.Surjective (projectiveDehomogenization K j) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨projectiveChartConstant K j a, projectiveDehomogenization_constant K j a⟩
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨x, rfl⟩ := hp
    exact ⟨x * projectiveCoordinateRatio K j i.val, by
      rw [map_mul, projectiveDehomogenization_ratio]⟩

/-- The homogeneous degree-zero localization at the distinguished coordinate
is the polynomial ring in the remaining coordinate ratios. -/
def projectiveDehomogenizationEquiv : H ≃+* Q :=
  RingEquiv.ofBijective (projectiveDehomogenization K j)
    ⟨projectiveDehomogenization_injective K j, projectiveDehomogenization_surjective K j⟩

@[simp]
theorem projectiveDehomogenizationEquiv_symm_X (i : {i : ι // i ≠ j}) :
    (projectiveDehomogenizationEquiv K j).symm (X i) = projectiveCoordinateRatio K j i.val :=
  (projectiveDehomogenizationEquiv K j).symm_apply_eq.mpr (projectiveDehomogenization_ratio K j i).symm

@[simp]
theorem projectiveDehomogenizationEquiv_symm_C (a : K) :
    (projectiveDehomogenizationEquiv K j).symm (C a : Q) = projectiveChartConstant K j a :=
  (projectiveDehomogenizationEquiv K j).symm_apply_eq.mpr (projectiveDehomogenization_constant K j a).symm

@[simp]
theorem projectiveDehomogenizationEquiv_apply_mk (n : ℕ) (p : P)
    (hp : p ∈ 𝒜 (n • (1 : ℕ))) :
    projectiveDehomogenizationEquiv K j
        (HomogeneousLocalization.Away.mk 𝒜 (projectiveCoordinate_mem_degreeOne K j) n p hp) =
      projectiveDehomogenizingEval K j p :=
  projectiveDehomogenization_mk K j n p hp

end StandardChart

end QtSelection.Geometry.AffineFamily
