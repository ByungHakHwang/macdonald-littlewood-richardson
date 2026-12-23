import QtSelection.Geometry.MonomialTangent.SymplecticReduction

/-!
# Split trace tests for commuting matrices

When a family of matrix words sends a cyclic vector to the coordinate basis,
the trace tests against the words have an explicit linear section. The
linearized commutator is in the kernel of these tests.
-/

open scoped Matrix

namespace QtSelection.Geometry.TraceBridge

variable {R ι : Type*} [CommRing R]

local notation "M" => Matrix ι ι R

/-- The rank-one matrix used to lift the given values of the trace tests. -/
def traceTestSection (v : ι → R) : (ι → R) →ₗ[R] M :=
  vecMulVecBilin R R v

@[simp] theorem traceTestSection_apply (v w : ι → R) :
    traceTestSection v w = Matrix.vecMulVec v w :=
  rfl

variable [Fintype ι]

/-- Pair a matrix with each member of a test family by the matrix trace. -/
def matrixTraceTest (W : ι → M) : M →ₗ[R] (ι → R) :=
  LinearMap.pi (fun i ↦ (Matrix.traceLinearMap ι R R).comp (LinearMap.mulLeft R (W i)))

@[simp] theorem matrixTraceTest_apply (W : ι → M) (C : M) (i : ι) :
    matrixTraceTest W C i = (W i * C).trace :=
  rfl

/-- The differential of the commutator over an arbitrary commutative ring. -/
def commutatorLinearization (X Y : M) : M × M →ₗ[R] M :=
  (LinearMap.mulRight R Y - LinearMap.mulLeft R Y).comp (LinearMap.fst R M M) +
    (LinearMap.mulLeft R X - LinearMap.mulRight R X).comp (LinearMap.snd R M M)

@[simp] theorem commutatorLinearization_apply (X Y : M) (p : M × M) :
    commutatorLinearization X Y p = p.1 * Y - Y * p.1 + (X * p.2 - p.2 * X) :=
  rfl

theorem commutatorLinearization_eq_momentLinearization {K : Type*} [Field K]
    (X Y : Matrix ι ι K) :
    commutatorLinearization X Y = SymplecticReduction.momentLinearization X Y :=
  LinearMap.ext fun _ ↦ rfl

private theorem trace_pairing_swap_of_commute (W A B : M) (h : Commute W B) :
    (W * (A * B)).trace = (W * (B * A)).trace := by
  rw [Matrix.trace_mul_cycle', ← mul_assoc B W A, h.symm.eq, mul_assoc]

variable [DecidableEq ι]

/-- A test family that sends the chosen vector to the coordinate basis
has the rank-one section as a right inverse. -/
theorem matrixTraceTest_rightInverse (W : ι → M) (v : ι → R)
    (hBasis : ∀ i, W i *ᵥ v = Pi.single i 1) :
    Function.RightInverse (traceTestSection v) (matrixTraceTest W) := by
  intro w
  funext i
  rw [matrixTraceTest_apply, traceTestSection_apply, Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec, hBasis i, single_one_dotProduct]

/-- Trace tests for the monomial words specified by the chosen exponents. -/
def wordTraceTest (X Y : M) (E : ι → ℕ × ℕ) : M →ₗ[R] (ι → R) :=
  matrixTraceTest fun i ↦ X ^ (E i).1 * Y ^ (E i).2

@[simp] theorem wordTraceTest_apply (X Y : M) (E : ι → ℕ × ℕ) (C : M) (i : ι) :
    wordTraceTest X Y E C i = (X ^ (E i).1 * Y ^ (E i).2 * C).trace :=
  rfl

/-- The trace tests of a cyclic word basis split as linear maps. -/
theorem wordTraceTest_comp_traceTestSection (X Y : M) (E : ι → ℕ × ℕ) (v : ι → R)
    (hBasis : ∀ i, (X ^ (E i).1 * Y ^ (E i).2) *ᵥ v = Pi.single i 1) :
    (wordTraceTest X Y E).comp (traceTestSection v) = LinearMap.id :=
  LinearMap.ext (matrixTraceTest_rightInverse _ v hBasis)

/-- For a commuting pair, the linearized commutator vanishes under every
word trace test. -/
theorem range_commutatorLinearization_le_ker_wordTraceTest
    (X Y : M) (hCommute : Commute X Y) (E : ι → ℕ × ℕ) :
    LinearMap.range (commutatorLinearization X Y) ≤ LinearMap.ker (wordTraceTest X Y E) := by
  rintro C ⟨p, rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  let W := X ^ (E i).1 * Y ^ (E i).2
  have hX : Commute W X :=
    ((Commute.refl X).pow_left _).mul_left (hCommute.symm.pow_left _)
  have hY : Commute W Y :=
    (hCommute.pow_left _).mul_left ((Commute.refl Y).pow_left _)
  change (W * (commutatorLinearization X Y p)).trace = 0
  simp only [commutatorLinearization_apply, mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub]
  rw [trace_pairing_swap_of_commute W p.1 Y hY, trace_pairing_swap_of_commute W p.2 X hX,
    sub_self, sub_self, zero_add]

section Map

variable {S : Type*} [CommRing S] (f : R →+* S)

/-- The trace tests commute with change of scalars on the matrix entries. -/
theorem map_wordTraceTest (X Y C : M) (E : ι → ℕ × ℕ) (i : ι) :
    f (wordTraceTest X Y E C i) = wordTraceTest (X.map f) (Y.map f) E (C.map f) i := by
  rw [wordTraceTest_apply, wordTraceTest_apply, AddMonoidHom.map_trace]
  change (f.mapMatrix (X ^ (E i).1 * Y ^ (E i).2 * C)).trace = _
  simp only [map_mul, map_pow]
  rfl

/-- The linearized commutator commutes with change of scalars on entries. -/
theorem map_commutatorLinearization (X Y : M) (p : M × M) :
    (commutatorLinearization X Y p).map f =
      commutatorLinearization (X.map f) (Y.map f) (p.1.map f, p.2.map f) := by
  simp only [commutatorLinearization_apply]
  change f.mapMatrix (p.1 * Y - Y * p.1 + (X * p.2 - p.2 * X)) = _
  simp only [map_add, map_sub, map_mul]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The rank-one section changes scalars entrywise. -/
theorem map_traceTestSection (v w : ι → R) :
    (traceTestSection v w).map f = traceTestSection (f ∘ v) (f ∘ w) := by
  ext i j
  simp only [traceTestSection_apply, Matrix.map_apply, Matrix.vecMulVec_apply,
    map_mul, Function.comp_apply]

end Map

end QtSelection.Geometry.TraceBridge
