import QtSelection.Geometry.MonomialTangent.TraceBridge.RegularForm

/-!
# Change of frame for the regular trace form

The degree-one trace on commuting multiplication matrices is unchanged
by the commutator terms contributed by differentiation of a frame.
The form commutes with pullback of relative Kähler differentials.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open Matrix ExteriorAlgebra MonomialChart.Representable

section Exterior

set_option quotPrecheck false
set_option hygiene false
local notation "E" => ExteriorAlgebra R M
local notation "P" => Matrix ι ι E
local notation "scalar" => fun X : Matrix ι ι R => Matrix.map X (algebraMap R E)
set_option hygiene true

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

private def HasOneFormEntries (A : P) : Prop :=
  ∀ i j, A i j ∈ LinearMap.range (ExteriorAlgebra.ι R)

omit [Fintype ι] in
private theorem hasOneFormEntries_map (A : Matrix ι ι M) :
    HasOneFormEntries (A.map (ExteriorAlgebra.ι R)) :=
  fun i j ↦ LinearMap.mem_range_self _ (A i j)

private theorem hasOneFormEntries_scalar_mul (X : Matrix ι ι R) {A : P}
    (hA : HasOneFormEntries A) : HasOneFormEntries (scalar X * A) := by
  intro i j
  rw [Matrix.mul_apply]
  apply Submodule.sum_mem
  intro k _
  change algebraMap R E (X i k) * A k j ∈ _
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hA k j)

private theorem hasOneFormEntries_mul_scalar {A : P} (hA : HasOneFormEntries A)
    (X : Matrix ι ι R) : HasOneFormEntries (A * scalar X) := by
  intro i j
  rw [Matrix.mul_apply]
  apply Submodule.sum_mem
  intro k _
  change A i k * algebraMap R E (X k j) ∈ _
  rw [← Algebra.commutes (R := R) (A := E) (X k j) (A i k), ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hA i k)

private theorem trace_scalar_mul (X : Matrix ι ι R) (A : P) :
    (scalar X * A).trace = (A * scalar X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Algebra.commutes (X j i) (A i j)

private theorem trace_mul_oneForm_swap {A B : P}
    (hA : HasOneFormEntries A) (hB : HasOneFormEntries B) :
    (A * B).trace = -(B * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j : ι ↦ A i j * B j i)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨a, ha⟩ := hA j i
  obtain ⟨b, hb⟩ := hB i j
  rw [← ha, ← hb]
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)

private theorem trace_mixedGauge (x y : Matrix ι ι R) {A B H : P}
    (hA : HasOneFormEntries A) (hH : HasOneFormEntries H)
    (hD : A * scalar y + scalar x * B = B * scalar x + scalar y * A) :
    (A * (H * scalar y - scalar y * H) + (H * scalar x - scalar x * H) * B).trace = 0 := by
  have h₁ : (A * (H * scalar y)).trace = -(H * (scalar y * A)).trace := by
    rw [← mul_assoc, ← trace_scalar_mul, ← mul_assoc]
    exact trace_mul_oneForm_swap (hasOneFormEntries_scalar_mul y hA) hH
  have h₂ : (A * (scalar y * H)).trace = -(H * (A * scalar y)).trace := by
    rw [← mul_assoc]
    exact trace_mul_oneForm_swap (hasOneFormEntries_mul_scalar hA y) hH
  have h₃ : (scalar x * H * B).trace = (H * (B * scalar x)).trace := by
    rw [mul_assoc, trace_scalar_mul, mul_assoc]
  rw [mul_sub, sub_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, h₁, h₂, h₃]
  rw [mul_assoc H]
  have hzero : A * scalar y - scalar y * A + (scalar x * B - B * scalar x) = 0 := by
    rw [sub_add_sub_comm, add_comm (scalar y * A), hD, sub_self]
  calc
    _ = (H * (A * scalar y - scalar y * A + (scalar x * B - B * scalar x))).trace := by
      rw [mul_add, mul_sub, mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
      abel
    _ = 0 := by rw [hzero, mul_zero, Matrix.trace_zero]

private theorem trace_quadraticGauge (x y : Matrix ι ι R) (h : Commute (scalar x) (scalar y))
    {H : P} (hH : HasOneFormEntries H) :
    ((H * scalar x - scalar x * H) * (H * scalar y - scalar y * H)).trace = 0 := by
  have h₁ : (H * scalar x * (H * scalar y)).trace =
      -(H * (scalar y * H * scalar x)).trace := by
    rw [← mul_assoc, ← trace_scalar_mul, ← mul_assoc (scalar y), ← mul_assoc (scalar y)]
    exact trace_mul_oneForm_swap
      (hasOneFormEntries_mul_scalar (hasOneFormEntries_scalar_mul y hH) x) hH
  have h₂ : (H * scalar x * (scalar y * H)).trace =
      -(H * (H * scalar y * scalar x)).trace := by
    rw [← mul_assoc, mul_assoc H (scalar x) (scalar y), h.eq, ← mul_assoc H]
    exact trace_mul_oneForm_swap
      (hasOneFormEntries_mul_scalar (hasOneFormEntries_mul_scalar hH y) x) hH
  have h₃ : (scalar x * H * (H * scalar y)).trace =
      (H * (H * scalar y * scalar x)).trace := by
    rw [mul_assoc, trace_scalar_mul, mul_assoc]
  have h₄ : (scalar x * H * (scalar y * H)).trace =
      (H * (scalar y * H * scalar x)).trace := by
    rw [mul_assoc, trace_scalar_mul, mul_assoc]
  rw [mul_sub, sub_mul, sub_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, h₁, h₂, h₃, h₄]
  abel

private theorem exteriorTrace_gauge (x y : Matrix ι ι R) (h : Commute (scalar x) (scalar y))
    {a b e : P} (hA : HasOneFormEntries a) (hH : HasOneFormEntries e)
    (hD : a * scalar y + scalar x * b = b * scalar x + scalar y * a) :
    ((a + (e * scalar x - scalar x * e)) * (b + (e * scalar y - scalar y * e))).trace =
      (a * b).trace := by
  let ux := e * scalar x - scalar x * e
  let uy := e * scalar y - scalar y * e
  change ((a + ux) * (b + uy)).trace = (a * b).trace
  have hmix : (a * uy + ux * b).trace = 0 := trace_mixedGauge x y hA hH hD
  have hquad : (ux * uy).trace = 0 := trace_quadraticGauge x y h hH
  rw [show (a + ux) * (b + uy) = a * b + (a * uy + ux * b) + ux * uy by noncomm_ring,
    Matrix.trace_add, Matrix.trace_add, hmix, hquad, add_zero, add_zero]

variable {S : Type*} [CommRing S] [Algebra S R] [Module S M]

/-- Apply a derivation to each matrix entry and include the result in degree one. -/
def matrixExteriorDerivative (D : Derivation S R M) (x : Matrix ι ι R) : P :=
  (x.map D).map (ExteriorAlgebra.ι R)

theorem matrixExteriorDerivative_mul (D : Derivation S R M) (x y : Matrix ι ι R) :
    matrixExteriorDerivative D (x * y) =
      matrixExteriorDerivative D x * scalar y + scalar x * matrixExteriorDerivative D y := by
  ext i j
  simp only [matrixExteriorDerivative, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
    map_sum, Derivation.leibniz, map_add, map_smul, Algebra.smul_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.commutes (y k j) (ExteriorAlgebra.ι R (D (x i k))), add_comm]

variable [DecidableEq ι]

private theorem scalar_mul_eq (x y : Matrix ι ι R) : scalar (x * y) = scalar x * scalar y :=
  ((algebraMap R E).mapMatrix).map_mul x y

private theorem matrixExteriorDerivative_conj (D : Derivation S R M) (u : (Matrix ι ι R)ˣ)
    (x : Matrix ι ι R) :
    scalar (u⁻¹).val * matrixExteriorDerivative D (u.val * x * (u⁻¹).val) * scalar u.val =
      matrixExteriorDerivative D x +
        ((scalar (u⁻¹).val * matrixExteriorDerivative D u.val) * scalar x -
          scalar x * (scalar (u⁻¹).val * matrixExteriorDerivative D u.val)) := by
  let du := matrixExteriorDerivative D u.val
  let x' := u.val * x * (u⁻¹).val
  have hx' : x' * u.val = u.val * x := by simp [x', mul_assoc]
  have hxL : (u⁻¹).val * x' = x * (u⁻¹).val := by simp [x', ← mul_assoc]
  have hu : scalar (u⁻¹).val * scalar u.val = 1 := by
    rw [← scalar_mul_eq, Units.inv_mul]
    exact ((algebraMap R E).mapMatrix).map_one
  have h := congrArg (matrixExteriorDerivative D) hx'
  rw [matrixExteriorDerivative_mul D x' u.val, matrixExteriorDerivative_mul D u.val x] at h
  change matrixExteriorDerivative D x' * scalar u.val + scalar x' * du =
    du * scalar x + scalar u.val * matrixExteriorDerivative D x at h
  change scalar (u⁻¹).val * matrixExteriorDerivative D x' * scalar u.val = _
  rw [mul_assoc, eq_sub_of_add_eq h, mul_sub, mul_add, ← mul_assoc _ (scalar u.val), hu, one_mul,
    ← mul_assoc _ (scalar x'), ← scalar_mul_eq, hxL, scalar_mul_eq]
  noncomm_ring

/-- The trace of the product of entrywise differentials of commuting matrices
is invariant under simultaneous conjugation by an arbitrary invertible frame. -/
theorem exteriorTrace_conj (D : Derivation S R M) (u : (Matrix ι ι R)ˣ)
    (x y : Matrix ι ι R) (hxy : Commute x y) :
    (matrixExteriorDerivative D (u.val * x * (u⁻¹).val) *
      matrixExteriorDerivative D (u.val * y * (u⁻¹).val)).trace =
      (matrixExteriorDerivative D x * matrixExteriorDerivative D y).trace := by
  let a := matrixExteriorDerivative D (u.val * x * (u⁻¹).val)
  let b := matrixExteriorDerivative D (u.val * y * (u⁻¹).val)
  let c := scalar u.val
  let c' := scalar (u⁻¹).val
  have hcc' : c * c' = 1 := by
    change scalar u.val * scalar (u⁻¹).val = _
    rw [← scalar_mul_eq, Units.mul_inv]
    exact ((algebraMap R E).mapMatrix).map_one
  have htr : ((c' * a * c) * (c' * b * c)).trace = (a * b).trace := by
    simp only [mul_assoc, ← mul_assoc c c', hcc', one_mul]
    change (scalar (u⁻¹).val * (a * (b * c))).trace = _
    rw [trace_scalar_mul, mul_assoc a, mul_assoc b, hcc', mul_one]
  have hdxy := congrArg (matrixExteriorDerivative D) hxy.eq
  rw [matrixExteriorDerivative_mul, matrixExteriorDerivative_mul] at hdxy
  change (a * b).trace = _
  rw [← htr]
  change ((c' * a * scalar u.val) *
    (c' * b * scalar u.val)).trace = _
  rw [matrixExteriorDerivative_conj D u x, matrixExteriorDerivative_conj D u y]
  exact exteriorTrace_gauge x y (hxy.map (algebraMap R E).mapMatrix)
    (hasOneFormEntries_map (x.map D))
    (hasOneFormEntries_scalar_mul (u⁻¹).val
      (hasOneFormEntries_map (u.val.map D))) hdxy

end Exterior

section Kaehler

variable (S : Type*) {R ι : Type*} [CommRing S] [CommRing R] [Algebra S R] [Fintype ι]

/-- The exterior-algebra value of the regular trace differential of two matrices. -/
def kaehlerTraceForm (x y : Matrix ι ι R) : ExteriorAlgebra R (KaehlerDifferential S R) :=
  (matrixExteriorDerivative (KaehlerDifferential.D S R) x *
    matrixExteriorDerivative (KaehlerDifferential.D S R) y).trace

/-- The regular trace form of a commuting pair is independent of its frame. -/
theorem kaehlerTraceForm_conj [DecidableEq ι] (u : (Matrix ι ι R)ˣ)
    (x y : Matrix ι ι R) (hxy : Commute x y) :
    kaehlerTraceForm S (u.val * x * (u⁻¹).val) (u.val * y * (u⁻¹).val) = kaehlerTraceForm S x y :=
  exteriorTrace_conj (KaehlerDifferential.D S R) u x y hxy

local notation "Ω" => KaehlerDifferential S R

private theorem oneForm_mul_mem_two (a b : Ω) :
    ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R b ∈ ⋀[R]^2 Ω := by
  apply ExteriorAlgebra.ιMulti_range R 2
  refine ⟨Fin.cases a (fun _ ↦ b), ?_⟩
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rfl

theorem kaehlerTraceForm_mem_two (x y : Matrix ι ι R) :
    kaehlerTraceForm S x y ∈ ⋀[R]^2 Ω := by
  simp only [kaehlerTraceForm, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    matrixExteriorDerivative, Matrix.map_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact oneForm_mul_mem_two S _ _

/-- The regular trace of a pair of coordinate differentials as a two-form. -/
def kaehlerTwoForm (x y : Matrix ι ι R) : ⋀[R]^2 Ω :=
  ⟨kaehlerTraceForm S x y, kaehlerTraceForm_mem_two S x y⟩

theorem kaehlerTwoForm_conj [DecidableEq ι] (u : (Matrix ι ι R)ˣ)
    (x y : Matrix ι ι R) (hxy : Commute x y) :
    kaehlerTwoForm S (u.val * x * (u⁻¹).val) (u.val * y * (u⁻¹).val) =
      kaehlerTwoForm S x y :=
  Subtype.ext (kaehlerTraceForm_conj S u x y hxy)

end Kaehler

section Tower

variable (S R T : Type*) [CommRing S] [CommRing R] [CommRing T]
variable [Algebra S R] [Algebra S T] [Algebra R T] [IsScalarTower S R T]

local notation "ΩR" => KaehlerDifferential S R
local notation "ΩT" => KaehlerDifferential S T
local notation "ER" => ExteriorAlgebra R ΩR
local notation "ET" => ExteriorAlgebra T ΩT

/-- Pull back the exterior algebra of relative Kähler differentials along a coefficient map. -/
def kaehlerExteriorPullback : ER →ₐ[R] ET :=
  ExteriorAlgebra.lift R
    ⟨((ExteriorAlgebra.ι T).restrictScalars R).comp (KaehlerDifferential.map S S R T),
      fun v ↦ ExteriorAlgebra.ι_sq_zero (KaehlerDifferential.map S S R T v)⟩

@[simp] theorem kaehlerExteriorPullback_ι (v : ΩR) :
    kaehlerExteriorPullback S R T (ExteriorAlgebra.ι R v) =
      ExteriorAlgebra.ι T (KaehlerDifferential.map S S R T v) :=
  ExteriorAlgebra.lift_ι_apply _ _ _ v

theorem kaehlerExteriorPullback_mem_two {ω : ER} (hω : ω ∈ ⋀[R]^2 ΩR) :
    kaehlerExteriorPullback S R T ω ∈ ⋀[T]^2 ΩT := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R 2] at hω
  refine Submodule.span_induction (p := fun z _ ↦
    kaehlerExteriorPullback S R T z ∈ ⋀[T]^2 ΩT) ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨v, rfl⟩
    apply ExteriorAlgebra.ιMulti_range T 2
    refine ⟨KaehlerDifferential.map S S R T ∘ v, ?_⟩
    rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod,
      List.map_ofFn]
    simp [Function.comp_def]
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul, ← IsScalarTower.algebraMap_smul T a]
    exact Submodule.smul_mem _ _ hx

/-- Pull back a regular two-form along a map of coefficient algebras. -/
def kaehlerTwoFormPullback : (⋀[R]^2 ΩR) →ₗ[R] (⋀[T]^2 ΩT) :=
  (((kaehlerExteriorPullback S R T).toLinearMap).comp (⋀[R]^2 ΩR).subtype).codRestrict
    ((⋀[T]^2 ΩT).restrictScalars R) fun ω ↦ kaehlerExteriorPullback_mem_two S R T ω.prop

theorem kaehlerExteriorPullback_trace {ι : Type*} [Fintype ι] (x y : Matrix ι ι R) :
    kaehlerExteriorPullback S R T (kaehlerTraceForm S x y) =
      kaehlerTraceForm S (x.map (algebraMap R T)) (y.map (algebraMap R T)) := by
  unfold kaehlerTraceForm
  rw [AddMonoidHom.map_trace, Matrix.map_mul]
  have h (z : Matrix ι ι R) :
      (matrixExteriorDerivative (KaehlerDifferential.D S R) z).map
        (kaehlerExteriorPullback S R T) =
      matrixExteriorDerivative (KaehlerDifferential.D S T) (z.map (algebraMap R T)) := by
    ext i j
    simp only [matrixExteriorDerivative, Matrix.map_apply, kaehlerExteriorPullback_ι,
      KaehlerDifferential.map_D]
  rw [h x, h y]

theorem kaehlerTwoFormPullback_trace {ι : Type*} [Fintype ι] (x y : Matrix ι ι R) :
    kaehlerTwoFormPullback S R T (kaehlerTwoForm S x y) =
      kaehlerTwoForm S (x.map (algebraMap R T)) (y.map (algebraMap R T)) :=
  Subtype.ext (kaehlerExteriorPullback_trace S R T x y)

end Tower

section Chart

variable {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι] {E : ι → ℕ × ℕ}

local notation "C" => CoordinateRing S E
local notation "universalPoint" => pointOfHom (AlgHom.id S C)

theorem regularChartTraceForm_eq_kaehlerTwoForm :
    regularChartTraceForm (S := S) E =
      kaehlerTwoForm S (universalPoint).x (universalPoint).y := by
  apply Subtype.ext
  simp only [regularChartTraceForm, Submodule.coe_sum, exteriorPower.ιMulti_apply_coe,
    kaehlerTwoForm, kaehlerTraceForm, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    matrixExteriorDerivative, Matrix.map_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rfl

/-- The regular form of the universal chart specializes to the trace of the
two multiplication matrices at an arbitrary algebra-valued point. -/
theorem kaehlerTwoFormPullback_regularChartTraceForm {R : Type*} [CommRing R] [Algebra S R]
    (f : C →ₐ[S] R) :
    letI : Algebra C R := f.toRingHom.toAlgebra
    letI : IsScalarTower S C R := IsScalarTower.of_algebraMap_eq (R := S) (S := C) (A := R)
      (fun s ↦ (f.commutes s).symm)
    kaehlerTwoFormPullback S C R (regularChartTraceForm (S := S) E) =
      kaehlerTwoForm S (pointOfHom f).x (pointOfHom f).y := by
  let _ : Algebra C R := f.toRingHom.toAlgebra
  let _ : IsScalarTower S C R := IsScalarTower.of_algebraMap_eq (R := S) (S := C) (A := R)
    (fun s ↦ (f.commutes s).symm)
  change kaehlerTwoFormPullback S C R (regularChartTraceForm (S := S) E) = _
  rw [regularChartTraceForm_eq_kaehlerTwoForm, kaehlerTwoFormPullback_trace]
  have h := pointOfHom_comp f (AlgHom.id S C)
  rw [AlgHom.comp_id] at h
  rw [h]
  rfl

end Chart

end QtSelection.Geometry.TraceBridge
