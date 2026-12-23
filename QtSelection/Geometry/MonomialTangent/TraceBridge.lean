import QtSelection.Geometry.MonomialChart.Representable
import QtSelection.Geometry.IdealTangent
import QtSelection.Geometry.MonomialTangent.SymplecticReduction

/-!
# Commuting-matrix directions at a monomial chart

First-order changes of the commuting operators induce ideal-valued
deformations. Evaluating the first-order term on the cyclic vector computes
the resulting element of the ideal tangent Hom space.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open MvPolynomial Matrix TrivSqZeroExt
open scoped Matrix
open QuadraticChart (Plane PlaneVar)
open MonomialChart.Representable (MatrixPoint)

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "A" => Plane (R := K)
local notation "M" => Matrix ι ι K
local notation "V" => (ι → K)

section Evaluation

variable {B : Type*} [Semiring B] [Algebra K B] (x y : B) (h : Commute x y)

private def evalPowers : Multiplicative (PlaneVar →₀ ℕ) →* B where
  toFun e := x ^ (e.toAdd .x) * y ^ (e.toAdd .y)
  map_one' := by
    change x ^ ((0 : PlaneVar →₀ ℕ) .x) * y ^ ((0 : PlaneVar →₀ ℕ) .y) = _
    simp
  map_mul' a b := by
    change x ^ (a.toAdd .x + b.toAdd .x) * y ^ (a.toAdd .y + b.toAdd .y) =
      (x ^ (a.toAdd .x) * y ^ (a.toAdd .y)) * (x ^ (b.toAdd .x) * y ^ (b.toAdd .y))
    rw [pow_add, pow_add, mul_assoc, ← mul_assoc (x ^ (b.toAdd .x)),
      (h.pow_pow (b.toAdd .x) (a.toAdd .y)).eq]
    simp only [mul_assoc]

/-- Evaluation in any algebra at two commuting elements. -/
private def evalPair : A →ₐ[K] B :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId K B) (evalPowers x y h)
    (fun a e ↦ Algebra.commutes a (evalPowers x y h e))

private theorem evalPair_monomial (e : PlaneVar →₀ ℕ) (c : K) :
    evalPair x y h (monomial e c) = algebraMap K B c * (x ^ (e .x) * y ^ (e .y)) :=
  AddMonoidAlgebra.liftNCRingHom_single (algebraMap K B) (evalPowers x y h)
    (fun a e ↦ Algebra.commutes a (evalPowers x y h e)) e c

@[simp] private theorem evalPair_x : evalPair (K := K) x y h (X .x) = x := by
  classical
  rw [MvPolynomial.X, evalPair_monomial]
  simp

@[simp] private theorem evalPair_y : evalPair (K := K) x y h (X .y) = y := by
  classical
  rw [MvPolynomial.X, evalPair_monomial]
  simp

end Evaluation

variable {exponents : ι → ℕ × ℕ} (P : MatrixPoint K exponents)

local notation "I" => P.toOperators.ideal
local notation "Q" => (A ⧸ I)

/-- The derivative of the commutator relation at the chart's commuting pair. -/
def closedPair (d : M × M) : Prop :=
  P.x * d.2 + d.1 * P.y = P.y * d.1 + d.2 * P.x

theorem closedPair_iff (d : M × M) : closedPair P d ↔
    (d.1 * P.y - P.y * d.1) + (P.x * d.2 - d.2 * P.x) = 0 := by
  have h : (d.1 * P.y - P.y * d.1) + (P.x * d.2 - d.2 * P.x) =
      (P.x * d.2 + d.1 * P.y) - (P.y * d.1 + d.2 * P.x) := by abel
  rw [h, sub_eq_zero, closedPair]

/-- Polynomial evaluation on the constant commuting matrices of the chart point. -/
def baseEval : A →ₐ[K] M := evalPair P.x P.y P.commute

@[simp] theorem baseEval_X_x : baseEval P (X .x) = P.x :=
  evalPair_x P.x P.y P.commute

@[simp] theorem baseEval_X_y : baseEval P (X .y) = P.y :=
  evalPair_y P.x P.y P.commute

private def move (x dx : M) : DualNumber M := ⟨x, dx⟩

omit [Field K] [Fintype ι] [DecidableEq ι] in
@[simp] private theorem move_fst (x dx : M) : (move x dx).fst = x := rfl
omit [Field K] [Fintype ι] [DecidableEq ι] in
@[simp] private theorem move_snd (x dx : M) : (move x dx).snd = dx := rfl

private theorem commute_moves (d : M × M) (hd : closedPair P d) :
    Commute (move P.x d.1) (move P.y d.2) := by
  apply TrivSqZeroExt.ext
  · exact P.commute
  · simpa only [DualNumber.snd_mul, move_fst, move_snd, closedPair] using hd

private def deformEval (d : M × M) (hd : closedPair P d) : A →ₐ[K] DualNumber M :=
  evalPair (move P.x d.1) (move P.y d.2) (commute_moves P d hd)

private theorem deformEval_fst (d : M × M) (hd : closedPair P d) (f : A) :
    (deformEval P d hd f).fst = baseEval P f := by
  have h : (fstHom K M M).comp (deformEval P d hd) = baseEval P := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v <;> simp [deformEval, baseEval]
  exact AlgHom.congr_fun h f

/-- The first-order matrix coefficient of every polynomial in the deformed pair. -/
def matrixDerivative (d : M × M) (hd : closedPair P d) : A →ₗ[K] M where
  toFun f := (deformEval P d hd f).snd
  map_add' f g := by rw [map_add, snd_add]
  map_smul' c f := by rw [map_smul, snd_smul]; rfl

@[simp] theorem matrixDerivative_X_x (d : M × M) (hd : closedPair P d) :
    matrixDerivative P d hd (X .x) = d.1 := by simp [matrixDerivative, deformEval]

@[simp] theorem matrixDerivative_X_y (d : M × M) (hd : closedPair P d) :
    matrixDerivative P d hd (X .y) = d.2 := by simp [matrixDerivative, deformEval]

@[simp] theorem matrixDerivative_C (d : M × M) (hd : closedPair P d) (c : K) :
    matrixDerivative P d hd (C c) = 0 := by
  change (deformEval P d hd (algebraMap K A c)).snd = 0
  rw [AlgHom.commutes]
  rfl

theorem matrixDerivative_mul (d : M × M) (hd : closedPair P d) (f g : A) :
    matrixDerivative P d hd (f * g) =
      baseEval P f * matrixDerivative P d hd g + matrixDerivative P d hd f * baseEval P g := by
  change (deformEval P d hd (f * g)).snd = _
  rw [map_mul, DualNumber.snd_mul, deformEval_fst, deformEval_fst]
  rfl

private theorem baseEval_toLin (f : A) : Matrix.toLinAlgEquiv' (baseEval P f) =
    P.toOperators.evaluate f := by
  have h : (Matrix.toLinAlgEquiv').toAlgHom.comp (baseEval P) = P.toOperators.evaluate := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v <;> simp [MatrixPoint.toOperators, baseEval]
  exact AlgHom.congr_fun h f

private theorem baseEval_mulVec (f : A) (v : V) :
    baseEval P f *ᵥ v = P.toOperators.evaluate f v := by
  rw [← baseEval_toLin P f, Matrix.toLinAlgEquiv'_apply]

private theorem baseEval_ideal (f : I) : baseEval P (f : A) = 0 := by
  apply Matrix.toLinAlgEquiv'.injective
  rw [baseEval_toLin, map_zero]
  exact f.property

private theorem orbit_mulVec (f : A) :
    P.toOperators.orbit f = baseEval P f *ᵥ P.vector := by
  rw [baseEval_mulVec]
  rfl

private theorem quotientEquiv_smul (f : A) (q : Q) :
    P.toOperators.quotientEquiv (f • q) = baseEval P f *ᵥ P.toOperators.quotientEquiv q := by
  change P.toOperators.quotientEquiv (Ideal.Quotient.mk I f * q) = _
  rw [MonomialChart.Operators.quotientEquiv_mul, MonomialChart.Operators.quotientAction_mk,
    baseEval_mulVec]

/-- A commuting-matrix direction induces a tangent homomorphism of the
embedded ideal. Its value is the first-order matrix applied to the cyclic vector. -/
def idealTangent (d : M × M) (hd : closedPair P d) : I →ₗ[A] Q where
  toFun f := P.toOperators.quotientEquiv.symm (matrixDerivative P d hd f *ᵥ P.vector)
  map_add' f g := by
    simp only [Submodule.coe_add, map_add, Matrix.add_mulVec]
  map_smul' f g := by
    apply P.toOperators.quotientEquiv.injective
    simp only [LinearEquiv.apply_symm_apply, RingHom.id_apply, quotientEquiv_smul]
    change matrixDerivative P d hd (f * (g : A)) *ᵥ P.vector =
      baseEval P f *ᵥ (matrixDerivative P d hd g *ᵥ P.vector)
    rw [matrixDerivative_mul, baseEval_ideal, mul_zero, add_zero, Matrix.mulVec_mulVec]

private theorem matrixDerivative_direction_add (d e : M × M) (hd : closedPair P d)
    (he : closedPair P e) (hde : closedPair P (d + e)) (f : A) :
    matrixDerivative P (d + e) hde f = matrixDerivative P d hd f + matrixDerivative P e he f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    abel
  | mul_X f j hf =>
    rw [matrixDerivative_mul, matrixDerivative_mul, matrixDerivative_mul, hf]
    cases j <;> simp only [matrixDerivative_X_x, matrixDerivative_X_y, Prod.fst_add, Prod.snd_add]
    all_goals noncomm_ring

private theorem matrixDerivative_direction_smul (r : K) (d : M × M)
    (hd : closedPair P d) (hrd : closedPair P (r • d)) (f : A) :
    matrixDerivative P (r • d) hrd f = r • matrixDerivative P d hd f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg, smul_add]
  | mul_X f j hf =>
    rw [matrixDerivative_mul, matrixDerivative_mul, hf]
    cases j <;> simp [Prod.smul_fst, Prod.smul_snd, smul_add]

/-- On any subspace satisfying linearized commutativity, matrix directions
induce a linear map to the tangent Hom space. -/
def tangentLinearMap (S : Submodule K (M × M)) (hS : ∀ d ∈ S, closedPair P d) :
    S →ₗ[K] (I →ₗ[A] Q) where
  toFun d := idealTangent P d (hS _ d.property)
  map_add' d e := by
    apply LinearMap.ext
    intro f
    change P.toOperators.quotientEquiv.symm
      (matrixDerivative P (d.val + e.val) _ f *ᵥ P.vector) =
      P.toOperators.quotientEquiv.symm (matrixDerivative P d.val _ f *ᵥ P.vector) +
        P.toOperators.quotientEquiv.symm (matrixDerivative P e.val _ f *ᵥ P.vector)
    rw [matrixDerivative_direction_add, Matrix.add_mulVec, map_add]
  map_smul' r d := by
    apply LinearMap.ext
    intro f
    change P.toOperators.quotientEquiv.symm
      (matrixDerivative P (r • d.val) _ f *ᵥ P.vector) =
      r • P.toOperators.quotientEquiv.symm (matrixDerivative P d.val _ f *ᵥ P.vector)
    rw [matrixDerivative_direction_smul, Matrix.smul_mulVec, map_smul]

@[simp] theorem tangentLinearMap_apply (S : Submodule K (M × M))
    (hS : ∀ d ∈ S, closedPair P d) (d : S) :
    tangentLinearMap P S hS d = idealTangent P d (hS _ d.property) := rfl

private theorem matrixDerivative_gauge (d : M × M) (hd : closedPair P d) (H : M)
    (h : d = (H * P.x - P.x * H, H * P.y - P.y * H)) (f : A) :
    matrixDerivative P d hd f = H * baseEval P f - baseEval P f * H := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [matrixDerivative_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.commutes c H, sub_self]
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg]
    noncomm_ring
  | mul_X f j hf =>
    rw [matrixDerivative_mul, hf, map_mul]
    cases j <;>
      simp only [baseEval, evalPair_x, evalPair_y, matrixDerivative_X_x, matrixDerivative_X_y, h]
    all_goals noncomm_ring

private def orbitDerivative (d : M × M) (hd : closedPair P d) : A →ₗ[K] V where
  toFun f := matrixDerivative P d hd f *ᵥ P.vector
  map_add' f g := by rw [map_add, Matrix.add_mulVec]
  map_smul' r f := by rw [map_smul, Matrix.smul_mulVec]; rfl

private theorem exists_gauge_of_idealTangent_eq_zero (d : M × M) (hd : closedPair P d)
    (hzero : idealTangent P d hd = 0) :
    ∃ H : M, d = (H * P.x - P.x * H, H * P.y - P.y * H) := by
  let J : Submodule K A := (I : Submodule A A).restrictScalars K
  have hJ : J ≤ LinearMap.ker (orbitDerivative P d hd) := by
    intro f hf
    let p : I := ⟨f, show f ∈ I from hf⟩
    have h := DFunLike.congr_fun hzero p
    have h' := congrArg (fun q ↦ P.toOperators.quotientEquiv q) h
    change matrixDerivative P d hd f *ᵥ P.vector = 0
    simpa only [idealTangent, orbitDerivative, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
      LinearMap.zero_apply, LinearEquiv.apply_symm_apply] using h'
  let D : Q →ₗ[K] V := (J.liftQ _ hJ).comp
    (Submodule.Quotient.restrictScalarsEquiv K (I : Submodule A A)).symm.toLinearMap
  let H : M := LinearMap.toMatrixAlgEquiv' (D.comp P.toOperators.quotientEquiv.symm.toLinearMap)
  have hOrbit (f : A) : H *ᵥ (baseEval P f *ᵥ P.vector) =
      matrixDerivative P d hd f *ᵥ P.vector := by
    rw [← orbit_mulVec]
    change Matrix.toLinAlgEquiv' H (P.toOperators.orbit f) = _
    rw [show Matrix.toLinAlgEquiv' H = D.comp P.toOperators.quotientEquiv.symm.toLinearMap by
          rw [show Matrix.toLinAlgEquiv' H =
            LinearMap.toMatrixAlgEquiv'.symm H from rfl,
            show H = LinearMap.toMatrixAlgEquiv' (D.comp P.toOperators.quotientEquiv.symm.toLinearMap)
              from rfl, AlgEquiv.symm_apply_apply]]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← MonomialChart.Operators.quotientEquiv_mk,
      LinearEquiv.symm_apply_apply]
    rfl
  have hGauge (g : A) :
      matrixDerivative P d hd g = H * baseEval P g - baseEval P g * H := by
    apply Matrix.toLinAlgEquiv'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨f, rfl⟩ := P.toOperators.orbit_surjective v
    simp only [Matrix.toLinAlgEquiv'_apply, orbit_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec P.vector (baseEval P g) (baseEval P f), ← map_mul,
      hOrbit (g * f), hOrbit f, matrixDerivative_mul, Matrix.add_mulVec]
    simp only [← Matrix.mulVec_mulVec, add_sub_cancel_left]
  refine ⟨H, Prod.ext ?_ ?_⟩
  · simpa only [matrixDerivative_X_x, baseEval, evalPair_x] using hGauge (X .x)
  · simpa only [matrixDerivative_X_y, baseEval, evalPair_y] using hGauge (X .y)

/-- A commuting-matrix direction induces zero ideal tangent exactly when it is
infinitesimal conjugation of the two coordinate matrices. -/
theorem idealTangent_eq_zero_iff (d : M × M) (hd : closedPair P d) :
    idealTangent P d hd = 0 ↔
      ∃ H : M, d = (H * P.x - P.x * H, H * P.y - P.y * H) := by
  constructor
  · exact exists_gauge_of_idealTangent_eq_zero P d hd
  · rintro ⟨H, h⟩
    ext f
    change P.toOperators.quotientEquiv.symm (matrixDerivative P d hd f *ᵥ P.vector) = 0
    rw [matrixDerivative_gauge P d hd H h, baseEval_ideal, mul_zero, zero_mul, sub_zero,
      Matrix.zero_mulVec, map_zero]

/-- Evaluate dual-number polynomials in the first-order commuting matrices. -/
def evalDualPlane (d : M × M) (hd : closedPair P d) : DualNumber A →ₐ[K] DualNumber M :=
  DualNumber.lift ⟨(deformEval P d hd, DualNumber.eps), DualNumber.eps_mul_eps,
    fun _ ↦ DualNumber.commute_eps_left _⟩

@[simp] theorem evalDualPlane_fst (d : M × M) (hd : closedPair P d) (z : DualNumber A) :
    (evalDualPlane P d hd z).fst = baseEval P z.fst := by
  simp [evalDualPlane, DualNumber.lift_apply_apply, deformEval_fst]

@[simp] theorem evalDualPlane_snd (d : M × M) (hd : closedPair P d) (z : DualNumber A) :
    (evalDualPlane P d hd z).snd = matrixDerivative P d hd z.fst + baseEval P z.snd := by
  simp [evalDualPlane, DualNumber.lift_apply_apply, deformEval_fst, matrixDerivative]

private theorem matrix_eq_zero_of_commute_of_mulVec_eq_zero (D : M)
    (hComm : ∀ p : A, Commute D (baseEval P p))
    (hZero : D *ᵥ P.vector = 0) : D = 0 := by
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro v
  obtain ⟨f, rfl⟩ := P.toOperators.orbit_surjective v
  simp only [map_zero, LinearMap.zero_apply, Matrix.toLinAlgEquiv'_apply, orbit_mulVec]
  rw [Matrix.mulVec_mulVec, (hComm f).eq, ← Matrix.mulVec_mulVec, hZero, Matrix.mulVec_zero]

private theorem matrixDerivative_ideal_commutes (d : M × M) (hd : closedPair P d) (f : I) (g : A) :
    Commute (matrixDerivative P d hd f) (baseEval P g) := by
  change matrixDerivative P d hd f * baseEval P g = baseEval P g * matrixDerivative P d hd f
  have h := congrArg (matrixDerivative P d hd) (mul_comm (f : A) g)
  simpa only [matrixDerivative_mul, baseEval_ideal, zero_mul, mul_zero, zero_add, add_zero]
    using h

/-- The first-order representation has precisely the embedded ideal
determined by the induced tangent homomorphism. -/
theorem idealOfHom_idealTangent_eq_kernel (d : M × M) (hd : closedPair P d) :
    idealOfHom I (idealTangent P d hd) = RingHom.ker (evalDualPlane P d hd).toRingHom := by
  ext z
  rw [mem_idealOfHom_iff]
  change (∃ h : z.fst ∈ I, Ideal.Quotient.mk I z.snd = -idealTangent P d hd ⟨z.fst, h⟩) ↔
    evalDualPlane P d hd z = 0
  have hfst : baseEval P z.fst = 0 ↔ z.fst ∈ I := by
    constructor
    · intro h
      change P.toOperators.evaluate z.fst = 0
      rw [← baseEval_toLin, h, map_zero]
    · intro h
      exact baseEval_ideal P (⟨z.fst, h⟩ : I)
  have hsnd (h : z.fst ∈ I) :
      Ideal.Quotient.mk I z.snd = -idealTangent P d hd ⟨z.fst, h⟩ ↔
        (matrixDerivative P d hd z.fst + baseEval P z.snd) *ᵥ P.vector = 0 := by
    rw [← P.toOperators.quotientEquiv.injective.eq_iff]
    simp only [MonomialChart.Operators.quotientEquiv_mk, orbit_mulVec, map_neg, idealTangent,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, Matrix.add_mulVec]
    rw [add_comm, eq_neg_iff_add_eq_zero]
  constructor
  · rintro ⟨hf, hs⟩
    apply TrivSqZeroExt.ext
    · rw [evalDualPlane_fst, fst_zero]
      exact hfst.mpr hf
    · rw [evalDualPlane_snd, snd_zero]
      refine matrix_eq_zero_of_commute_of_mulVec_eq_zero P _ (fun p ↦ ?_) ((hsnd hf).mp hs)
      exact (matrixDerivative_ideal_commutes P d hd ⟨z.fst, hf⟩ p).add_left
        ((Commute.all z.snd p).map (baseEval P))
  · intro h
    have hf := congrArg TrivSqZeroExt.fst h
    have hs := congrArg TrivSqZeroExt.snd h
    rw [evalDualPlane_fst, fst_zero] at hf
    rw [evalDualPlane_snd, snd_zero] at hs
    refine ⟨hfst.mp hf, (hsnd (hfst.mp hf)).mpr ?_⟩
    rw [hs, Matrix.zero_mulVec]

section TraceReduction

open SymplecticReduction

private theorem closed_of_mem_commutingDeformations (d : M × M)
    (hd : d ∈ commutingDeformations P.x P.y) : closedPair P d :=
  (closedPair_iff P d).mpr (LinearMap.mem_ker.mp hd)

/-- The tangent map from commuting matrix deformations before quotienting. -/
def commutingDeformationToIdealTangent :
    commutingDeformations P.x P.y →ₗ[K] (I →ₗ[A] Q) :=
  tangentLinearMap P (commutingDeformations P.x P.y) (closed_of_mem_commutingDeformations P)

private theorem commutingDeformationToIdealTangent_zero_iff (d : commutingDeformations P.x P.y) :
    commutingDeformationToIdealTangent P d = 0 ↔ d ∈ gaugeInDeformations P.x P.y := by
  rw [commutingDeformationToIdealTangent, tangentLinearMap_apply, idealTangent_eq_zero_iff]
  change (∃ H : M, d.val = (H * P.x - P.x * H, H * P.y - P.y * H)) ↔
    ∃ H : M, matrixGauge P.x P.y H = d.val
  simp only [matrixGauge_apply, eq_comm]

/-- Quotienting out the commuting matrix gauge directions yields a linear map
into the ideal tangent space. -/
def reducedIdealTangentMap : reducedSpace P.x P.y →ₗ[K] (I →ₗ[A] Q) :=
  (gaugeInDeformations P.x P.y).liftQ (commutingDeformationToIdealTangent P)
    fun d hd ↦ LinearMap.mem_ker.mpr ((commutingDeformationToIdealTangent_zero_iff P d).mpr hd)

@[simp] theorem reducedIdealTangentMap_mk (d : commutingDeformations P.x P.y) :
    reducedIdealTangentMap P (Submodule.Quotient.mk d) = commutingDeformationToIdealTangent P d :=
  rfl

theorem reducedIdealTangentMap_injective : Function.Injective (reducedIdealTangentMap P) := by
  apply (injective_iff_map_eq_zero (reducedIdealTangentMap P)).mpr
  intro z hz
  obtain ⟨d, rfl⟩ := (gaugeInDeformations P.x P.y).mkQ_surjective z
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact (commutingDeformationToIdealTangent_zero_iff P d).mp hz

variable [FiniteDimensional K
  (P.toOperators.ideal →ₗ[Plane (R := K)] Plane (R := K) ⧸ P.toOperators.ideal)]

/-- If the ideal tangent dimension equals twice the chart length, its matrix
description modulo gauge is an isomorphism. -/
def reducedIdealTangentEquiv (hRank : Module.finrank K (I →ₗ[A] Q) = 2 * Fintype.card ι) :
    reducedSpace P.x P.y ≃ₗ[K] (I →ₗ[A] Q) :=
  (reducedIdealTangentMap P).linearEquivOfInjective (reducedIdealTangentMap_injective P) <|
    (finrank_reducedSpace_of_wordBasis P.x P.y P.commute P.vector exponents P.word_eq).trans hRank.symm

/-- The matrix trace form on the ideal tangent space in this chart. -/
def chartTraceForm (hRank : Module.finrank K (I →ₗ[A] Q) = 2 * Fintype.card ι) :
    LinearMap.BilinForm K (I →ₗ[A] Q) :=
  LinearMap.BilinForm.congr (reducedIdealTangentEquiv P hRank) (reducedTraceForm P.x P.y)

theorem chartTraceForm_mk (hRank : Module.finrank K (I →ₗ[A] Q) = 2 * Fintype.card ι)
    (p q : commutingDeformations P.x P.y) :
    chartTraceForm P hRank (commutingDeformationToIdealTangent P p)
      (commutingDeformationToIdealTangent P q) = traceForm p.val q.val := by
  let e := reducedIdealTangentEquiv P hRank
  change reducedTraceForm P.x P.y
    (e.symm (e (Submodule.Quotient.mk p))) (e.symm (e (Submodule.Quotient.mk q))) = _
  simp

theorem chartTraceForm_nondegenerate (hRank : Module.finrank K (I →ₗ[A] Q) = 2 * Fintype.card ι) :
    (chartTraceForm P hRank).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.congr (reducedIdealTangentEquiv P hRank)
    (reducedTraceForm_nondegenerate P.x P.y)

theorem chartTraceForm_isAlt (hRank : Module.finrank K (I →ₗ[A] Q) = 2 * Fintype.card ι) :
    (chartTraceForm P hRank).IsAlt := by
  intro x
  exact reducedTraceForm_isAlt P.x P.y ((reducedIdealTangentEquiv P hRank).symm x)

end TraceReduction

end QtSelection.Geometry.TraceBridge
